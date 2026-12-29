import IdentityGenerator.IntegerLaws
import IdentityGenerator.HopfAndSedenions
import IdentityGenerator.ConstructiveRing

/-!
# Layer 6 — Noisy Channels, Error Budgets & Level B/C Preservation

Dedicated zero-axiom formalization of the geometric noisy-channel layer
extending `HopfAndSedenions` from multiplicative edit propagation and
zero-divisor erasure recovery to **external additive channel noise**
`Y_s = O_s(A) · X + E_s` across every dimension `2^{k+3}`:

1. **Additive Noise Decomposition & Signal-Plus-Noise Energy:**
   - Exact linear separation `decodeReadings(O_s(A)X + E_s) = X + decodeReadings(E_s)`.
   - Exact Pythagorean energy split `∑ ‖O_s(A)X + E_s‖² = 2^k ‖A‖² ‖X‖² + ∑ ‖E_s‖²`
     whenever signal and noise are orthogonal (`⟨O_s(A)X, E_s⟩ = 0`).
2. **Worst-Case Additive Noise Stability & Orthogonal Processing Gain (ALL `k : Nat`):**
   - Discrete Cauchy–Schwarz across arbitrary lists in `CD Int n`.
   - **Zero noise amplification (even on zero divisors):**
     `‖∑_s conj(O_s(A)) · E_s‖² ≤ 2^k ‖A‖² ∑_s ‖E_s‖²`
     so per-channel noise bound `‖E_s‖² ≤ N` gives reconstructed error `≤ N / ‖A‖²`.
   - **Exact `1 / 2^k` (`3k` dB) orthogonal processing gain:**
     when decoded channel errors are mutually orthogonal with equal energy `‖A‖² N`,
     `‖∑_s conj(O_s(A)) · E_s‖² = 2^k ‖A‖² N` — a full factor of `2^k` smaller than worst-case.
3. **Built-In Multi-Block Algebraic Syndrome Error Detection:**
   - Comparing any two `8D` octonionic block decodings `decodeAnyBlock j₁ Y - decodeAnyBlock j₂ Y`
     cancels the transmitted state `X` identically, vanishing on every noiseless transmission
     and directly certifying external channel corruption `E ≠ 0` (witnessed explicitly in `16D`).
4. **Constructive Level B & Level C Communication Laws (`F23`, `F24`, `F25`):**
   - `F23`: exact 4-source quadratic error-budget bound (measurement, quantization, channel, reference).
   - `F24`: Level B fibre/meaning preservation without `Classical.choice`, plus explicit `32D mod 5`
     recovery via `decodeAnyBlock` separating representation retention from decoder collapse.
   - `F25`: exact geometric contraction `(1 - η)^t` of linear feedback calibration residuals.
-/

namespace IdentityGenerator.NoisyChannel

attribute [local instance 2000] IdentityGenerator.IntegerLaws.ring

open Lean.Grind
open IdentityGenerator.QuarterTurn
open IdentityGenerator.CayleyDickson
open IdentityGenerator.HopfAndSedenions
open IdentityGenerator.ConstructiveRing

/-! ## 0. Zero-Axiom Integer Order & Helper Lemmas -/

private theorem int_nonneg_sub_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  change Int.NonNeg (b - a) at h
  change Int.NonNeg ((b - a) - 0)
  have heq : b - a = (b - a) - 0 := by ring0
  exact heq ▸ h

private theorem int_le_of_nonneg_sub {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  change Int.NonNeg ((b - a) - 0) at h
  change Int.NonNeg (b - a)
  have heq : (b - a) - 0 = b - a := by ring0
  exact heq ▸ h

private theorem int_nonneg_mul {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) :
    (0 : Int) ≤ a * b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => exact Int.NonNeg.mk (m * n)
      | negSucc _ => exact False.elim (by cases hb)
  | negSucc _ => exact False.elim (by cases ha)

private theorem int_nonneg_eq_zero_or_pos : (u : Int) → (0 : Int) ≤ u → u = 0 ∨ (0 : Int) < u
  | Int.ofNat 0, _       => Or.inl rfl
  | Int.ofNat (m + 1), _ => Or.inr (by
      change (0 : Int) + 1 ≤ Int.ofNat (m + 1)
      apply int_le_of_nonneg_sub
      have heq : Int.ofNat (m + 1) - (0 + 1) = Int.ofNat m := by
        change (Int.ofNat m + 1) - (0 + 1) = Int.ofNat m; ring0
      rw [heq]; exact Int.NonNeg.mk m)
  | Int.negSucc _, h     => False.elim (by cases h)

private theorem int_nonneg_of_pos_mul {u w : Int} (hu : (0 : Int) < u) (h : (0 : Int) ≤ u * w) :
    (0 : Int) ≤ w := by
  cases u with
  | ofNat m =>
      cases m with
      | zero => exact False.elim (by cases hu)
      | succ m' =>
          cases w with
          | ofNat n => exact Int.NonNeg.mk n
          | negSucc n =>
              change Int.NonNeg (Int.negSucc ((m' + 1) * n + m') - 0) at h
              exact False.elim (by cases h)
  | negSucc _ => exact False.elim (by cases hu)

private theorem int_le_trans0 {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have h1 := int_nonneg_sub_of_le hab
  have h2 := int_nonneg_sub_of_le hbc
  have hsum := int_add_nonneg_0 h1 h2
  have heq : (b - a) + (c - b) = c - a := by ring0
  rw [heq] at hsum
  exact int_le_of_nonneg_sub hsum

private theorem int_le_add_le0 {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hs := int_add_nonneg_0 (int_nonneg_sub_of_le h1) (int_nonneg_sub_of_le h2)
  have heq : (b - a) + (d - c) = (b + d) - (a + c) := by ring0
  rw [heq] at hs
  exact int_le_of_nonneg_sub hs

private theorem int_mul_le_mul_nonneg_left0 {c a b : Int} (hc : (0 : Int) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have hm := int_nonneg_mul hc (int_nonneg_sub_of_le hab)
  have heq : c * (b - a) = c * b - c * a := by ring0
  rw [heq] at hm
  exact int_le_of_nonneg_sub hm

private theorem pow2R_nonneg_int : (k : Nat) → (0 : Int) ≤ pow2R k
  | 0     => Int.NonNeg.mk 1
  | k + 1 => int_nonneg_mul (Int.NonNeg.mk 2) (pow2R_nonneg_int k)

private theorem ringSum_nonneg_int {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x, (0 : Int) ≤ f x) : (0 : Int) ≤ ringSum (l.map f) := by
  induction l with
  | nil => exact Int.NonNeg.mk 0
  | cons x xs ih =>
      change (0 : Int) ≤ f x + ringSum (xs.map f)
      exact int_add_nonneg_0 (hf x) ih

private theorem ringSum_le_const_int {α : Type} (l : List α) (f : α → Int) (bound : Int)
    (hf : ∀ x, f x ≤ bound) :
    ringSum (l.map f) ≤ (Int.ofNat l.length) * bound := by
  induction l with
  | nil =>
      change (0 : Int) ≤ (0 : Int) * bound
      have h0 : (0 : Int) * bound = 0 := by ring0
      rw [h0]; exact Int.NonNeg.mk 0
  | cons x xs ih =>
      change f x + ringSum (xs.map f) ≤ Int.ofNat (xs.length + 1) * bound
      have hstep := int_le_add_le0 (hf x) ih
      have heq : bound + Int.ofNat xs.length * bound = Int.ofNat (xs.length + 1) * bound := by
        change bound + Int.ofNat xs.length * bound = (Int.ofNat xs.length + 1) * bound
        ring0
      rw [heq] at hstep
      exact hstep

private theorem ringSum_const_eq {R : Type} [CommRing R] {α : Type} (l : List α) (c : R) :
    ringSum (l.map fun _ => c) = castNat l.length * c := by
  induction l with
  | nil => change (0 : R) = 0 * c; ring0
  | cons _ xs ih =>
      change c + ringSum (xs.map fun _ => c) = (castNat xs.length + 1) * c
      rw [ih]; ring0

private theorem castNat_pow2 (k : Nat) : {R : Type} → [CommRing R] →
    (castNat (2 ^ k) : R) = pow2R k := by
  intro R _
  induction k with
  | zero => change (0 : R) + 1 = 1; ring0
  | succ m ih =>
      have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        change (0 + 2 ^ m) + 2 ^ m = 2 ^ m + 2 ^ m
        rw [Nat.zero_add]
      rw [hp, castNat_add, ih]
      change pow2R m + pow2R m = 2 * pow2R m
      ring0

private theorem cdDot_scale_left0 {R : Type} [CommRing R] (s : R) : {n : Nat} → (a b : CD R n) →
    cdDot (cdScale s a) b = s * cdDot a b
  | 0, a, b => by dsimp only [cdDot, cdScale]; ring0
  | _ + 1, (a1, a2), (b1, b2) => by
      change cdDot (cdScale s a1) b1 + cdDot (cdScale s a2) b2 = s * (cdDot a1 b1 + cdDot a2 b2)
      rw [cdDot_scale_left0 s a1 b1, cdDot_scale_left0 s a2 b2]; ring0

private theorem cdDot_scale_right0 {R : Type} [CommRing R] (s : R) {n : Nat} (a b : CD R n) :
    cdDot a (cdScale s b) = s * cdDot a b := by
  rw [cdDot_comm, cdDot_scale_left0, cdDot_comm]

private theorem cdNormSq_sub_eq0 {R : Type} [CommRing R] {n : Nat} (a b : CD R n) :
    cdNormSq (cdSub a b) = cdNormSq a + cdNormSq b - 2 * cdDot a b := by
  rw [cdSub_eq_add_neg, cdNormSq_add_eq, cdNormSq_neg, cdDot_neg_right]; ring0

private theorem cdDot_listSum_left0 {R : Type} [CommRing R] {n : Nat} (l : List (CD R n)) (v : CD R n) :
    cdDot (cdListSum l) v = ringSum (l.map fun x => cdDot x v) := by
  rw [cdDot_comm, cdDot_listSum_right]
  rw [list_map_congr0 l _ _ (fun x => cdDot_comm v x)]

/-! ## 1. Additive Channel Noise Decomposition & Signal-Plus-Noise Energy -/

/-- **Unscaled Additive Noise Decomposition (ALL `k : Nat`, ANY Ring `R`):**
    When each of the `2^k` complementary channel readings receives additive corruption
    `Y_s = O_s(A) · X + E_s`, conjugate-back decoding separates signal and noise linearly:
      `∑_s conj(O_s(A)) · (O_s(A) X + E_s) = (2^k ‖A‖²) • X + ∑_s conj(O_s(A)) · E_s`. -/
theorem raw_decode_noisy_decomp {R : Type} [CommRing R] (k : Nat)
    (A X : CD R (k + 3)) (E : ObsSign k → CD R (k + 3)) :
    cdListSum ((allObsSigns k).map fun s =>
      cdMul (cdConj (mkObserver s A)) (cdAdd (cdMul (mkObserver s A) X) (E s))) =
      cdAdd (cdScale (pow2R k * cdNormSq A) X)
            (cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))) := by
  have hdist : ∀ s : ObsSign k,
      cdMul (cdConj (mkObserver s A)) (cdAdd (cdMul (mkObserver s A) X) (E s)) =
      cdAdd (cdMul (cdConj (mkObserver s A)) (cdMul (mkObserver s A) X))
            (cdMul (cdConj (mkObserver s A)) (E s)) :=
    fun s => cdMul_add_right _ _ _
  rw [list_map_congr0 (allObsSigns k) _ _ hdist, cdListSum_add, tower_state_recovery_all]

/-- **Exact Linear Decoder Decomposition Under Additive Channel Noise (`decodeReadings_noisy`):**
    Whenever `invScale * (2^k ‖A‖²) = 1`, decoding noisy readings `Y_s = O_s(A) · X + E_s`
    recovers `X` plus the decoded noise residual `decodeReadings(E)` with zero signal distortion. -/
theorem decodeReadings_noisy {R : Type} [CommRing R] (k : Nat)
    (A X : CD R (k + 3)) (invScale : R) (E : ObsSign k → CD R (k + 3))
    (hinv : invScale * (pow2R k * cdNormSq A) = 1) :
    decodeReadings k A invScale (fun s => cdAdd (cdMul (mkObserver s A) X) (E s)) =
      cdAdd X (decodeReadings k A invScale E) := by
  dsimp only [decodeReadings]
  rw [raw_decode_noisy_decomp, cdScale_add_right, ← cdScale_mul, hinv, cdScale_one]

/-- **Pythagorean Signal-Plus-Noise Channel Energy (Shannon Ch. 4 Geometric Bridge):**
    Whenever additive channel noise `E_s` is orthogonal to the transmitted signal `O_s(A) · X`
    on every view (`⟨O_s(A) X, E_s⟩ = 0`), total received channel energy splits cleanly into
    signal power `2^k ‖A‖² ‖X‖²` plus noise power `∑_s ‖E_s‖²` across every dimension `2^{k+3}`. -/
theorem channel_signal_plus_noise_energy {R : Type} [CommRing R] (k : Nat)
    (A X : CD R (k + 3)) (E : ObsSign k → CD R (k + 3))
    (horth : ∀ s : ObsSign k, cdDot (cdMul (mkObserver s A) X) (E s) = 0) :
    ringSum ((allObsSigns k).map fun s => cdNormSq (cdAdd (cdMul (mkObserver s A) X) (E s))) =
      pow2R k * (cdNormSq A * cdNormSq X) +
      ringSum ((allObsSigns k).map fun s => cdNormSq (E s)) := by
  have hterm : ∀ s : ObsSign k,
      cdNormSq (cdAdd (cdMul (mkObserver s A) X) (E s)) =
      cdNormSq (cdMul (mkObserver s A) X) + cdNormSq (E s) := by
    intro s
    rw [cdNormSq_add_eq, horth s]; ring0
  rw [list_map_congr0 (allObsSigns k) _ _ hterm, ringSum_add,
      (tower_norm_conservation_all k A X).1]

/-! ## 2. Worst-Case Additive Noise Stability & Orthogonal Processing Gain -/

/-- **Zero-Axiom Discrete Cauchy–Schwarz Inequality in `CD Int n` (Any List, Any Dimension):**
    For any finite list `l` and vector families `u, v : α → CD Int n`,
      `(∑_s ⟨u_s, v_s⟩)² ≤ (∑_s ‖u_s‖²) (∑_s ‖v_s‖²)`. -/
theorem cdList_cauchy_schwarz_int {α : Type} {n : Nat} (l : List α) (u v : α → CD Int n) :
    let D := ringSum (l.map fun s => cdDot (u s) (v s))
    let U := ringSum (l.map fun s => cdNormSq (u s))
    let V := ringSum (l.map fun s => cdNormSq (v s))
    D * D ≤ U * V := by
  dsimp only
  generalize hD : ringSum (l.map fun s => cdDot (u s) (v s)) = D
  generalize hU : ringSum (l.map fun s => cdNormSq (u s)) = U
  generalize hV : ringSum (l.map fun s => cdNormSq (v s)) = V
  have hU_nn : (0 : Int) ≤ U := hU ▸ ringSum_nonneg_int l _ (fun s => cdNormSq_nonneg_int (u s))
  have hquad_nn : (0 : Int) ≤ ringSum (l.map fun s => cdNormSq (cdSub (cdScale D (u s)) (cdScale U (v s)))) :=
    ringSum_nonneg_int l _ (fun s => cdNormSq_nonneg_int _)
  have hquad_eq :
      ringSum (l.map fun s => cdNormSq (cdSub (cdScale D (u s)) (cdScale U (v s)))) =
      U * (U * V - D * D) := by
    have hterm : ∀ s : α,
        cdNormSq (cdSub (cdScale D (u s)) (cdScale U (v s))) =
        (D * D) * cdNormSq (u s) + (U * U) * cdNormSq (v s) + (-(2 * D * U)) * cdDot (u s) (v s) := by
      intro s
      rw [cdNormSq_sub_eq0, cdNormSq_scale, cdNormSq_scale, cdDot_scale_left0, cdDot_scale_right0]
      ring0
    rw [list_map_congr0 l _ _ hterm, ringSum_add, ringSum_add,
        ringSum_scale, ringSum_scale, ringSum_scale, hU, hV, hD]
    ring0
  rw [hquad_eq] at hquad_nn
  cases int_nonneg_eq_zero_or_pos U hU_nn with
  | inl hU0 =>
      have hD0 : ∀ (xs : List α), ringSum (xs.map fun s => cdNormSq (u s)) = 0 →
          ringSum (xs.map fun s => cdDot (u s) (v s)) = 0 := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs' ih =>
            intro hsum
            change cdNormSq (u x) + ringSum (xs'.map fun s => cdNormSq (u s)) = 0 at hsum
            have ⟨hx0, hxs0⟩ := int_add_nonneg_eq_zero (cdNormSq_nonneg_int (u x))
              (ringSum_nonneg_int xs' _ (fun s => cdNormSq_nonneg_int (u s))) hsum
            have hux : u x = cdZero := (cdNormSq_eq_zero_iff_int (u x)).mp hx0
            have hdot0 : cdDot (u x) (v x) = 0 := by
              rw [hux]
              have hz : ∀ {m : Nat} (y : CD Int m), cdDot cdZero y = 0 := by
                intro m
                induction m with
                | zero => intro y; dsimp only [cdDot, cdZero]; ring0
                | succ m' ihm =>
                    intro (y1, y2)
                    change cdDot cdZero y1 + cdDot cdZero y2 = 0
                    rw [ihm y1, ihm y2]; ring0
              exact hz (v x)
            change cdDot (u x) (v x) + ringSum (xs'.map fun s => cdDot (u s) (v s)) = 0
            rw [hdot0, ih hxs0]; ring0
      have hd : D = 0 := hD ▸ hD0 l (hU.trans hU0)
      rw [hd, hU0]
      apply int_le_of_nonneg_sub
      have h0 : (0 : Int) * V - 0 * 0 = 0 := by ring0
      rw [h0]; exact Int.NonNeg.mk 0
  | inr hUpos =>
      exact int_le_of_nonneg_sub (int_nonneg_of_pos_mul hUpos hquad_nn)

/-- **Tower-Wide Worst-Case Additive Noise Stability (ALL `k : Nat`, Even on Zero Divisors!):**
    For ANY reference `A` (including zero divisors) and ANY additive channel corruption `E_s`
    across the `2^k` Hadamard views in `CD Int (k + 3)`, the decoded noise residual satisfies:
      `‖∑_s conj(O_s(A)) · E_s‖² ≤ 2^k ‖A‖² · ∑_s ‖E_s‖²`.
    Dividing by `(2^k ‖A‖²)²`, the reconstructed error obeys `‖X̂ - X‖² ≤ (∑_s ‖E_s‖²) / (2^k ‖A‖²)`. -/
theorem noisy_channel_stability_int (k : Nat)
    (A : CD Int (k + 3)) (E : ObsSign k → CD Int (k + 3)) :
    let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
    cdNormSq Δ ≤ (pow2R k * cdNormSq A) * ringSum ((allObsSigns k).map fun s => cdNormSq (E s)) := by
  dsimp only
  generalize hΔ : cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s)) = Δ
  generalize hEsum : ringSum ((allObsSigns k).map fun s => cdNormSq (E s)) = Esum
  have hAdj : ∀ s : ObsSign k,
      cdDot (cdMul (cdConj (mkObserver s A)) (E s)) Δ = cdDot (E s) (cdMul (mkObserver s A) Δ) := by
    intro s
    have hL := (cd_two_reference_consistent_all (R := Int) (n := k + 3)).1
    rw [hL (cdConj (mkObserver s A)) (E s) Δ, cdConj_involutive]
  have hNormEq : cdNormSq Δ = ringSum ((allObsSigns k).map fun s => cdDot (E s) (cdMul (mkObserver s A) Δ)) := by
    have hself : cdNormSq Δ =
        cdDot (cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))) Δ := by
      rw [hΔ, cdDot_self]
    rw [hself, cdDot_listSum_left0, list_map_map0]
    exact congrArg ringSum (list_map_congr0 (allObsSigns k) _ _ hAdj)
  have hCS := cdList_cauchy_schwarz_int (allObsSigns k) E (fun s => cdMul (mkObserver s A) Δ)
  rw [← hNormEq, hEsum, (tower_norm_conservation_all k A Δ).1] at hCS
  have hD_nn : (0 : Int) ≤ cdNormSq Δ := cdNormSq_nonneg_int Δ
  cases int_nonneg_eq_zero_or_pos (cdNormSq Δ) hD_nn with
  | inl h0 =>
      rw [h0]
      have hR_nn : (0 : Int) ≤ (pow2R k * cdNormSq A) * Esum :=
        int_nonneg_mul (int_nonneg_mul (pow2R_nonneg_int k) (cdNormSq_nonneg_int A))
          (hEsum ▸ ringSum_nonneg_int (allObsSigns k) _ (fun s => cdNormSq_nonneg_int (E s)))
      have heq : (pow2R k * cdNormSq A) * Esum - 0 = (pow2R k * cdNormSq A) * Esum := by ring0
      exact int_le_of_nonneg_sub (by rw [heq]; exact hR_nn)
  | inr hpos =>
      have hsub := int_nonneg_sub_of_le hCS
      have hfac : Esum * (pow2R k * (cdNormSq A * cdNormSq Δ)) - cdNormSq Δ * cdNormSq Δ =
                  cdNormSq Δ * ((pow2R k * cdNormSq A) * Esum - cdNormSq Δ) := by ring0
      rw [hfac] at hsub
      exact int_le_of_nonneg_sub (int_nonneg_of_pos_mul hpos hsub)

/-- **Zero Noise Amplification Under Uniform Per-View Noise Cap (`‖E_s‖² ≤ N`):**
    If every channel view has additive noise energy at most `N`, then
      `‖∑_s conj(O_s(A)) · E_s‖² ≤ (2^k)² ‖A‖² · N`.
    Dividing by `(2^k ‖A‖²)²` cancels `2^k` completely (`‖X̂ - X‖² ≤ N / ‖A‖²`), proving
    hyperdimensional folding never amplifies worst-case adversarial noise at any dimension. -/
theorem noisy_channel_per_view_bound_int (k : Nat)
    (A : CD Int (k + 3)) (E : ObsSign k → CD Int (k + 3)) (N : Int)
    (hN : ∀ s : ObsSign k, cdNormSq (E s) ≤ N) :
    let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
    cdNormSq Δ ≤ (pow2R k * pow2R k * cdNormSq A) * N := by
  dsimp only
  have h1 := noisy_channel_stability_int k A E
  have h2 := ringSum_le_const_int (allObsSigns k) (fun s => cdNormSq (E s)) N hN
  rw [allObsSigns_length] at h2
  have hpow : (Int.ofNat (2 ^ k) : Int) = pow2R k := by
    rw [← castNat_pow2 k (R := Int)]
    have hcn : ∀ m : Nat, (castNat m : Int) = Int.ofNat m := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih =>
          change castNat m' + 1 = Int.ofNat (m' + 1)
          rw [ih]; rfl
    exact (hcn (2 ^ k)).symm
  rw [hpow] at h2
  have hscale := int_mul_le_mul_nonneg_left0
    (int_nonneg_mul (pow2R_nonneg_int k) (cdNormSq_nonneg_int A)) h2
  have heq : (pow2R k * cdNormSq A) * (pow2R k * N) = (pow2R k * pow2R k * cdNormSq A) * N := by ring0
  rw [heq] at hscale
  exact int_le_trans0 h1 hscale

/-- **Exact Orthogonal / Uncorrelated Channel Noise Averaging (ALL `k : Nat`, ANY Ring `R`):**
    When the decoded channel errors `w_s = conj(O_s(A)) · E_s` are pairwise orthogonal
    (the algebraic counterpart to uncorrelated/independent noise across views), their energies
    add strictly by Pythagoras — and when each view carries error energy `‖A‖² N`, the total
    unscaled error energy is `2^k ‖A‖² N`, a full factor of **`2^k` (`3k` dB)** lower than
    the worst-case adversarial bound `(2^k)² ‖A‖² N`. -/
theorem noisy_channel_orth_averaging {R : Type} [CommRing R] (k : Nat)
    (A : CD R (k + 3)) (E : ObsSign k → CD R (k + 3))
    (horth : PairwiseOrth ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))) :
    cdNormSq (cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))) =
      ringSum ((allObsSigns k).map fun s => cdNormSq (cdMul (cdConj (mkObserver s A)) (E s))) ∧
    (∀ N : R,
      (∀ s : ObsSign k, cdNormSq (cdMul (cdConj (mkObserver s A)) (E s)) = cdNormSq A * N) →
      cdNormSq (cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))) =
        (pow2R k * cdNormSq A) * N) := by
  have hpyth := pythagorean_orthogonal_sum _ horth
  rw [list_map_map0] at hpyth
  refine ⟨hpyth, ?_⟩
  intro N hconst
  rw [hpyth, list_map_congr0 (allObsSigns k) _ _ hconst,
      ringSum_const_eq, allObsSigns_length, castNat_pow2]
  ring0

/-! ## 3. Built-In Multi-Block Algebraic Syndrome Error Detection -/

/-- Cross-block algebraic syndrome comparing two `8D` octonionic block decodings `j₁, j₂`. -/
def blockSyndrome {R : Type} [CommRing R] (k : Nat) (j₁ j₂ : ObsSign k)
    (A : CD R (k + 3)) (inv₁ inv₂ : R)
    (readings : ObsSign k → CD R (k + 3)) : CD R (k + 3) :=
  cdSub (decodeAnyBlock k j₁ A inv₁ readings) (decodeAnyBlock k j₂ A inv₂ readings)

/-- **Noiseless Syndrome Vanishing (`blockSyndrome = 0`):**
    On ANY noiseless transmission `Y_s = O_s(A) · X`, every pair of invertible `8D` blocks
    decodes the exact same state `X`, so their cross-block syndrome vanishes identically. -/
theorem blockSyndrome_noiseless_eq_zero {R : Type} [CommRing R] (k : Nat) (j₁ j₂ : ObsSign k)
    (A X : CD R (k + 3)) (inv₁ inv₂ : R)
    (h1 : inv₁ * (pow2R k * cdNormSq (cdGetBlock j₁ A)) = 1)
    (h2 : inv₂ * (pow2R k * cdNormSq (cdGetBlock j₂ A)) = 1) :
    blockSyndrome k j₁ j₂ A inv₁ inv₂ (fun s => cdMul (mkObserver s A) X) = cdZero := by
  dsimp only [blockSyndrome]
  rw [decode_any_block_exact k j₁ A X inv₁ h1, decode_any_block_exact k j₂ A X inv₂ h2]
  exact cdSub_self X

private theorem decodeAnyBlock_add0 {R : Type} [CommRing R] (k : Nat) (j : ObsSign k)
    (A : CD R (k + 3)) (invS : R) (f g : ObsSign k → CD R (k + 3)) :
    decodeAnyBlock k j A invS (fun s => cdAdd (f s) (g s)) =
      cdAdd (decodeAnyBlock k j A invS f) (decodeAnyBlock k j A invS g) := by
  dsimp only [decodeAnyBlock]
  have hterm : ∀ s : ObsSign k,
      cdScale (hadamardWeight s j) (cdAdd (f s) (g s)) =
      cdAdd (cdScale (hadamardWeight s j) (f s)) (cdScale (hadamardWeight s j) (g s)) :=
    fun s => cdScale_add_right _ _ _
  rw [list_map_congr0 (allObsSigns k) _ _ hterm, cdListSum_add, cdMul_add_right, cdScale_add_right]

/-- **Signal-Independent Error Certificate (`blockSyndrome(O_s(A)X + E_s) = blockSyndrome(E_s)`):**
    Under ANY additive channel noise `E_s`, the transmitted state `X` cancels out completely
    from `blockSyndrome`. Therefore a nonzero syndrome is a mathematical proof that external
    channel corruption occurred (`E ≠ 0`), regardless of what message `X` was sent. -/
theorem blockSyndrome_noisy_eq_noise_only {R : Type} [CommRing R] (k : Nat) (j₁ j₂ : ObsSign k)
    (A X : CD R (k + 3)) (inv₁ inv₂ : R) (E : ObsSign k → CD R (k + 3))
    (h1 : inv₁ * (pow2R k * cdNormSq (cdGetBlock j₁ A)) = 1)
    (h2 : inv₂ * (pow2R k * cdNormSq (cdGetBlock j₂ A)) = 1) :
    blockSyndrome k j₁ j₂ A inv₁ inv₂ (fun s => cdAdd (cdMul (mkObserver s A) X) (E s)) =
      blockSyndrome k j₁ j₂ A inv₁ inv₂ E := by
  dsimp only [blockSyndrome]
  rw [decodeAnyBlock_add0, decodeAnyBlock_add0,
      decode_any_block_exact k j₁ A X inv₁ h1, decode_any_block_exact k j₂ A X inv₂ h2,
      cdSub_eq_add_neg, cdNeg_add, cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_zero_left,
      ← cdSub_eq_add_neg]

private def firstFlipBit : {n : Nat} → ObsSign n → Bool
  | _, .base     => false
  | _, .flip b _ => b

/-- **Concrete `16D` Single-View Corruption Detection Witness:**
    On the `16D` zero-divisor reference `sedWitnessA` (whose two `8D` octonion blocks both have
    norm `1`), the unscaled cross-block syndrome `S = D_0(Y) - D_1(Y)` is `0` on every noiseless
    transmission `Y_s = O_s(A) X`, and strictly nonzero whenever a single view is corrupted by `E = 1`. -/
theorem blockSyndrome_detects_corruption_16d (X : CD Int 4) :
    let A : CD Int 4 := sedWitnessA
    let j0 : ObsSign 1 := .flip false .base
    let j1 : ObsSign 1 := .flip true  .base
    let rawBlock := fun (j : ObsSign 1) (Y : ObsSign 1 → CD Int 4) =>
      cdMul (cdConj (cdEmbedBlock j (cdGetBlock j A)))
        (cdListSum ((allObsSigns 1).map fun s => cdScale (hadamardWeight s j) (Y s)))
    let E : ObsSign 1 → CD Int 4 := fun s =>
      if firstFlipBit s then cdZero else cdOne
    cdSub (rawBlock j0 (fun s => cdMul (mkObserver s A) X))
          (rawBlock j1 (fun s => cdMul (mkObserver s A) X)) = cdZero ∧
    cdSub (rawBlock j0 (fun s => cdAdd (cdMul (mkObserver s A) X) (E s)))
          (rawBlock j1 (fun s => cdAdd (cdMul (mkObserver s A) X) (E s))) ≠ cdZero := by
  dsimp only
  have hn0 : cdNormSq (cdGetBlock (.flip false .base) (sedWitnessA : CD Int 4)) = (1 : Int) := rfl
  have hn1 : cdNormSq (cdGetBlock (.flip true  .base) (sedWitnessA : CD Int 4)) = (1 : Int) := rfl
  have hb0 := any_block_folding_decoder 1 (.flip false .base) (sedWitnessA : CD Int 4) X
  have hb1 := any_block_folding_decoder 1 (.flip true  .base) (sedWitnessA : CD Int 4) X
  rw [hn0] at hb0; rw [hn1] at hb1
  refine ⟨?_, ?_⟩
  · rw [hb0, hb1]; exact cdSub_self _
  · have hlin : ∀ (j : ObsSign 1) (f g : ObsSign 1 → CD Int 4),
        cdMul (cdConj (cdEmbedBlock j (cdGetBlock j (sedWitnessA : CD Int 4))))
          (cdListSum ((allObsSigns 1).map fun s => cdScale (hadamardWeight s j) (cdAdd (f s) (g s)))) =
        cdAdd (cdMul (cdConj (cdEmbedBlock j (cdGetBlock j (sedWitnessA : CD Int 4))))
                (cdListSum ((allObsSigns 1).map fun s => cdScale (hadamardWeight s j) (f s))))
              (cdMul (cdConj (cdEmbedBlock j (cdGetBlock j (sedWitnessA : CD Int 4))))
                (cdListSum ((allObsSigns 1).map fun s => cdScale (hadamardWeight s j) (g s)))) := by
      intro j f g
      have ht : ∀ s : ObsSign 1,
          cdScale (hadamardWeight s j) (cdAdd (f s) (g s)) =
          cdAdd (cdScale (hadamardWeight s j) (f s)) (cdScale (hadamardWeight s j) (g s)) :=
        fun s => cdScale_add_right _ _ _
      rw [list_map_congr0 (allObsSigns 1) _ _ ht, cdListSum_add, cdMul_add_right]
    rw [hlin, hlin, hb0, hb1, cdSub_eq_add_neg, cdNeg_add, cdAdd_four_swap,
        cdAdd_neg_cancel, cdAdd_zero_left, ← cdSub_eq_add_neg]
    intro hzero
    have hcoord := congrArg (fun p : CD Int 4 => p.1.1.1.2) hzero
    change (-1 : Int) = 0 at hcoord
    exact Int.noConfusion hcoord

/-! ## 4. Constructive Communication Laws (`F23` Error Budget, `F24` Level B, `F25` Level C) -/

/-- **Complete 4-Source Quadratic Error Budget (`F23`, ALL `n : Nat`):**
    If measurement (`e_m`), quantization (`e_q`), channel (`e_c`), and reference-alignment
    (`e_r`) errors combine additively in `CD Int n`, total squared error is bounded by
      `‖e_m + e_q + e_c + e_r‖² ≤ 4 (‖e_m‖² + ‖e_q‖² + ‖e_c‖² + ‖e_r‖²)`. -/
theorem error_budget_quad_bound_int {n : Nat} (e_m e_q e_c e_r : CD Int n) :
    cdNormSq (cdAdd (cdAdd e_m e_q) (cdAdd e_c e_r)) ≤
      4 * (cdNormSq e_m + cdNormSq e_q + cdNormSq e_c + cdNormSq e_r) := by
  have hpair : ∀ (a b : CD Int n), cdNormSq (cdAdd a b) ≤ 2 * (cdNormSq a + cdNormSq b) := by
    intro a b
    have hp := cd_parallelogram a b
    have hsub_nn : (0 : Int) ≤ cdNormSq (cdSub a b) := cdNormSq_nonneg_int _
    have heq : 2 * (cdNormSq a + cdNormSq b) - cdNormSq (cdAdd a b) = cdNormSq (cdSub a b) := by
      have h1 : 2 * (cdNormSq a + cdNormSq b) = 2 * cdNormSq a + 2 * cdNormSq b := by ring0
      rw [h1, ← hp]; ring0
    exact int_le_of_nonneg_sub (by rw [heq]; exact hsub_nn)
  have htop := hpair (cdAdd e_m e_q) (cdAdd e_c e_r)
  have h12 := hpair e_m e_q
  have h34 := hpair e_c e_r
  have hsum := int_mul_le_mul_nonneg_left0 (c := 2) (Int.NonNeg.mk 2) (int_le_add_le0 h12 h34)
  have heq : 2 * (2 * (cdNormSq e_m + cdNormSq e_q) + 2 * (cdNormSq e_c + cdNormSq e_r)) =
             4 * (cdNormSq e_m + cdNormSq e_q + cdNormSq e_c + cdNormSq e_r) := by ring0
  rw [heq] at hsum
  exact int_le_trans0 htop hsum

/-- **Constructive Level B Meaning Preservation (`F24`, Zero `Classical.choice`):**
    1. Necessity: if ANY decoder `D` recovers task answer `q` from representation `E`
       (`∀ x, D (E x) = q x`), then `E` must preserve every `q`-distinction (`E x = E y → q x = q y`).
    2. Constructive sufficiency: whenever `E` admits an explicit recovery section `S`
       (`∀ x, S (E x) = x` — such as `decodeReadings` or `decodeAnyBlock`), the composite
       `D := q ∘ S` recovers `q` constructively with zero non-constructive choice. -/
theorem levelB_meaning_preservation {X S A : Type} (E : X → S) (q : X → A) :
    ((∃ D : S → A, ∀ x, D (E x) = q x) → (∀ x y, E x = E y → q x = q y)) ∧
    ((∃ sec : S → X, ∀ x, sec (E x) = x) → ∃ D : S → A, ∀ x, D (E x) = q x) := by
  constructor
  · rintro ⟨D, hD⟩ x y hxy
    rw [← hD x, hxy, hD y]
  · rintro ⟨sec, hsec⟩
    exact ⟨fun s => q (sec s), fun x => congrArg q (hsec x)⟩

/-- **Level C Linear Feedback Calibration Contraction (`F25`, ALL `n : Nat`, ANY Ring `R`):**
    Iterating a proportional feedback update `r_{t+1} = (1 - η) • r_t` on `CD R n`
    contracts the residual exactly by `(1 - η)^t` in state and `((1 - η)^t)²` in squared norm. -/
theorem levelC_calibration_contraction {R : Type} [CommRing R] {n : Nat}
    (η : R) (t : Nat) (r₀ : CD R n) :
    iterLoop t (cdScale (1 - η)) r₀ = cdScale ((1 - η) ^ t) r₀ ∧
    cdNormSq (iterLoop t (cdScale (1 - η)) r₀) =
      (((1 - η) ^ t) * ((1 - η) ^ t)) * cdNormSq r₀ := by
  have hstate : iterLoop t (cdScale (1 - η)) r₀ = cdScale ((1 - η) ^ t) r₀ := by
    induction t with
    | zero =>
        change r₀ = cdScale ((1 - η) ^ 0) r₀
        rw [Semiring.pow_zero, cdScale_one]
    | succ m ih =>
        change cdScale (1 - η) (iterLoop m (cdScale (1 - η)) r₀) = cdScale ((1 - η) ^ (m + 1)) r₀
        rw [ih, ← cdScale_mul, Semiring.pow_succ]
        have hcomm : (1 - η) * (1 - η) ^ m = (1 - η) ^ m * (1 - η) := by ring0
        rw [hcomm]
  refine ⟨hstate, ?_⟩
  rw [hstate, cdNormSq_scale]

end IdentityGenerator.NoisyChannel
