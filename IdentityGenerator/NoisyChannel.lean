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

/-! ## 5. Exact Orthogonal Noise Projection, ML Optimality & Irreducibility–Uncheckability Duality -/

private theorem cdDot_add_right0 {R : Type} [CommRing R] : {n : Nat} → (a b c : CD R n) →
    cdDot a (cdAdd b c) = cdDot a b + cdDot a c
  | 0, a, b, c => by dsimp only [cdDot, cdAdd]; ring0
  | _ + 1, (a1, a2), (b1, b2), (c1, c2) => by
      change cdDot a1 (cdAdd b1 c1) + cdDot a2 (cdAdd b2 c2) =
             (cdDot a1 b1 + cdDot a2 b2) + (cdDot a1 c1 + cdDot a2 c2)
      rw [cdDot_add_right0 a1 b1 c1, cdDot_add_right0 a2 b2 c2]; ring0

private theorem cdDot_sub_right0 {R : Type} [CommRing R] {n : Nat} (a b c : CD R n) :
    cdDot a (cdSub b c) = cdDot a b - cdDot a c := by
  rw [cdSub_eq_add_neg, cdDot_add_right0, cdDot_neg_right]; ring0

private theorem cdSub_eq_zero_imp {R : Type} [CommRing R] {n : Nat} {x y : CD R n}
    (h : cdSub x y = cdZero) : x = y := by
  have h1 := congrArg (fun z => cdAdd z y) h
  rw [cdSub_eq_add_neg, cdAdd_assoc, cdAdd_comm (cdNeg y) y,
      cdAdd_neg_cancel, cdAdd_zero_right, cdAdd_zero_left] at h1
  exact h1

private theorem cdScale_neg_left0 {R : Type} [CommRing R] {n : Nat} (c : R) (x : CD R n) :
    cdScale (-c) x = cdNeg (cdScale c x) := by
  have h0 : cdAdd (cdScale c x) (cdScale (-c) x) = cdZero := by
    rw [← cdScale_add_left]
    have hz : c + -c = (0 : R) := by ring0
    rw [hz, cdScale_zero]
  have h1 := congrArg (cdAdd (cdNeg (cdScale c x))) h0
  rw [← cdAdd_assoc, cdAdd_comm (cdNeg (cdScale c x)) (cdScale c x),
      cdAdd_neg_cancel, cdAdd_zero_left, cdAdd_zero_right] at h1
  exact h1

private theorem cdListSum_zeros0 {R : Type} [CommRing R] {n : Nat} {α : Type} (l : List α) :
    cdListSum (l.map fun _ => (cdZero : CD R n)) = cdZero := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
      change cdAdd cdZero (cdListSum (xs.map fun _ => (cdZero : CD R n))) = cdZero
      rw [cdAdd_zero_left, ih]

private theorem ringSum_zeros0 {R : Type} [CommRing R] {α : Type} (l : List α) :
    ringSum (l.map fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
      change (0 : R) + ringSum (xs.map fun _ => (0 : R)) = 0
      rw [ih]; ring0

private theorem list_mem_append_left0 {α : Type} {a : α} : {xs ys : List α} → a ∈ xs → a ∈ xs ++ ys
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: _, _, List.Mem.tail _ h => List.Mem.tail _ (list_mem_append_left0 h)

private theorem list_mem_append_right0 {α : Type} {a : α} : (xs : List α) → {ys : List α} → a ∈ ys → a ∈ xs ++ ys
  | [], _, h => h
  | _ :: xs, _, h => List.Mem.tail _ (list_mem_append_right0 xs h)

private theorem list_mem_map0 {α β : Type} (f : α → β) {a : α} : {l : List α} → a ∈ l → f a ∈ l.map f
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (list_mem_map0 f h)

private theorem mem_allObsSigns0 : {k : Nat} → (s : ObsSign k) → s ∈ allObsSigns k
  | _, .base => List.Mem.head []
  | _, .flip false r => list_mem_append_left0 (list_mem_map0 (ObsSign.flip false) (mem_allObsSigns0 r))
  | _, .flip true  r => list_mem_append_right0 _ (list_mem_map0 (ObsSign.flip true) (mem_allObsSigns0 r))

private theorem ringSum_nonneg_eq_zero_mem_int {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x, (0 : Int) ≤ f x) (h0 : ringSum (l.map f) = 0) :
    ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
      change f y + ringSum (ys.map f) = 0 at h0
      have ⟨hy0, hys0⟩ := int_add_nonneg_eq_zero (hf y) (ringSum_nonneg_int ys f hf) h0
      intro x hx
      cases hx with
      | head _ => exact hy0
      | tail _ hmem => exact ih hys0 x hmem

private theorem pow2R_ne_zero_int : (k : Nat) → (pow2R k : Int) ≠ 0
  | 0 => fun h => Nat.noConfusion (Int.ofNat.inj h)
  | m + 1 => fun h => by
      change (2 : Int) * pow2R m = 0 at h
      cases int_mul_eq_zero h with
      | inl h2 => exact Nat.noConfusion (Int.ofNat.inj h2)
      | inr hm => exact pow2R_ne_zero_int m hm

/-- **Exact Orthogonal Projection Residual (ALL `k : Nat`, ANY Ring `R`, Zero Division):**
    For any reference `A` (including zero divisors) and any readings/noise `E`, the unscaled
    projection residual `R_s = (2^k ‖A‖²) • E_s - O_s(A) · Δ_raw` is strictly orthogonal
    to EVERY codeword `(O_s(A) · v)_s` in the `(2^k · 2^{k+3})`-dimensional reading space. -/
theorem channel_residual_orth_codeword {R : Type} [CommRing R] (k : Nat)
    (A v : CD R (k + 3)) (E : ObsSign k → CD R (k + 3)) :
    let c := pow2R k * cdNormSq A
    let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
    ringSum ((allObsSigns k).map fun s =>
      cdDot (cdMul (mkObserver s A) v) (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) = 0 := by
  dsimp only
  let c := pow2R k * cdNormSq A
  let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
  have hAdj := (cd_two_reference_consistent_all (R := R) (n := k + 3)).1
  have hterm : ∀ s : ObsSign k,
      cdDot (cdMul (mkObserver s A) v) (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ)) =
      c * cdDot v (cdMul (cdConj (mkObserver s A)) (E s)) +
      (-1 : R) * cdDot v (cdMul (cdConj (mkObserver s A)) (cdMul (mkObserver s A) Δ)) := by
    intro s
    rw [cdDot_sub_right0, cdDot_scale_right0,
        hAdj (mkObserver s A) v (E s),
        hAdj (mkObserver s A) v (cdMul (mkObserver s A) Δ)]
    ring0
  rw [list_map_congr0 (allObsSigns k) _ _ hterm, ringSum_add, ringSum_scale, ringSum_scale,
      ← list_map_map0 (cdDot v), ← cdDot_listSum_right,
      ← list_map_map0 (cdDot v), ← cdDot_listSum_right,
      tower_state_recovery_all, cdDot_scale_right0]
  ring0

/-- **Exact Unscaled Pythagorean Noise Decomposition (ALL `k : Nat`, ANY Ring `R`):**
    The total received noise energy splits identically into decoded signal-space error energy
    plus rejected orthogonal-complement energy — even when `A` is a maximally blind zero divisor:
      `(2^k ‖A‖²)² ∑_s ‖E_s‖² = (2^k ‖A‖²) ‖Δ_raw‖² + ∑_s ‖(2^k ‖A‖²) • E_s - O_s(A) Δ_raw‖²`. -/
theorem channel_noise_pythagorean_unscaled {R : Type} [CommRing R] (k : Nat)
    (A : CD R (k + 3)) (E : ObsSign k → CD R (k + 3)) :
    let c := pow2R k * cdNormSq A
    let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
    (c * c) * ringSum ((allObsSigns k).map fun s => cdNormSq (E s)) =
      c * cdNormSq Δ +
      ringSum ((allObsSigns k).map fun s => cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) := by
  dsimp only
  let c := pow2R k * cdNormSq A
  let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
  have hdecomp : ∀ s : ObsSign k,
      cdScale c (E s) = cdAdd (cdMul (mkObserver s A) Δ)
                              (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ)) := by
    intro s
    rw [cdSub_eq_add_neg, cdAdd_comm (cdScale c (E s)), ← cdAdd_assoc,
        cdAdd_neg_cancel, cdAdd_zero_left]
  have hterm : ∀ s : ObsSign k,
      (c * c) * cdNormSq (E s) =
      cdNormSq (cdMul (mkObserver s A) Δ) +
      2 * cdDot (cdMul (mkObserver s A) Δ) (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ)) +
      cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ)) := by
    intro s
    have h1 := congrArg cdNormSq (hdecomp s)
    rw [cdNormSq_scale, cdNormSq_add_eq] at h1
    exact h1
  rw [← ringSum_scale, list_map_congr0 (allObsSigns k) _ _ hterm,
      ringSum_add, ringSum_add, ringSum_scale,
      channel_residual_orth_codeword k A Δ E,
      (tower_norm_conservation_all k A Δ).1]
  ring0

/-- **Exact Sharpness of Worst-Case Additive Noise Bound (`noisy_channel_stability_int`):**
    For every nonzero `A ∈ CD Int (k + 3)`, the worst-case bound
    `‖Δ_raw‖² ≤ (2^k ‖A‖²) ∑_s ‖E_s‖²` attains equality (`ratio = 1.0000`) **if and only if**
    the noise is a coherent codeword `(2^k ‖A‖²) • E_s = O_s(A) · Δ_raw` on every view `s`. -/
theorem noisy_channel_stability_eq_iff_codeword_int (k : Nat)
    (A : CD Int (k + 3)) (hA : A ≠ cdZero) (E : ObsSign k → CD Int (k + 3)) :
    let c := pow2R k * cdNormSq A
    let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
    cdNormSq Δ = c * ringSum ((allObsSigns k).map fun s => cdNormSq (E s)) ↔
      ∀ s : ObsSign k, cdScale c (E s) = cdMul (mkObserver s A) Δ := by
  dsimp only
  let c := pow2R k * cdNormSq A
  let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (E s))
  have hc_ne : c ≠ 0 := by
    intro h0
    cases int_mul_eq_zero h0 with
    | inl h1 => exact pow2R_ne_zero_int k h1
    | inr h2 => exact hA ((cdNormSq_eq_zero_iff_int A).mp h2)
  have hpyth := channel_noise_pythagorean_unscaled k A E
  dsimp only at hpyth
  constructor
  · intro heq
    have hR0 : ringSum ((allObsSigns k).map fun s =>
        cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) = 0 := by
      have h1 : c * cdNormSq Δ = (c * c) * ringSum ((allObsSigns k).map fun s => cdNormSq (E s)) := by
        rw [heq]; ring0
      rw [← h1] at hpyth
      have hsub : ringSum ((allObsSigns k).map fun s =>
          cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) =
          c * cdNormSq Δ - c * cdNormSq Δ := by
        have h2 := congrArg (fun z => z - c * cdNormSq Δ) hpyth
        have hl : c * cdNormSq Δ - c * cdNormSq Δ =
            c * cdNormSq Δ + ringSum ((allObsSigns k).map fun s =>
              cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) - c * cdNormSq Δ := h2
        have hr : c * cdNormSq Δ + ringSum ((allObsSigns k).map fun s =>
            cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) - c * cdNormSq Δ =
            ringSum ((allObsSigns k).map fun s =>
              cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) := by ring0
        rw [hr] at hl
        exact hl.symm
      rw [hsub]; ring0
    intro s
    have hns : cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ)) = 0 :=
      ringSum_nonneg_eq_zero_mem_int (allObsSigns k) _ (fun t => cdNormSq_nonneg_int _)
        hR0 s (mem_allObsSigns0 s)
    exact cdSub_eq_zero_imp ((cdNormSq_eq_zero_iff_int _).mp hns)
  · intro hall
    have hR0 : ringSum ((allObsSigns k).map fun s =>
        cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ))) = 0 := by
      have hzero : ∀ s : ObsSign k,
          cdNormSq (cdSub (cdScale c (E s)) (cdMul (mkObserver s A) Δ)) = 0 := by
        intro s; rw [hall s, cdSub_self, cdNormSq_zero]
      rw [list_map_congr0 (allObsSigns k) _ _ hzero, ringSum_zeros0]
    rw [hR0] at hpyth
    have hprod : c * (cdNormSq Δ - c * ringSum ((allObsSigns k).map fun s => cdNormSq (E s))) = 0 := by
      have hr : c * (cdNormSq Δ - c * ringSum ((allObsSigns k).map fun s => cdNormSq (E s))) =
          (c * cdNormSq Δ + 0) - (c * c) * ringSum ((allObsSigns k).map fun s => cdNormSq (E s)) := by ring0
      rw [hr, ← hpyth]; ring0
    cases int_mul_eq_zero hprod with
    | inl hc0 => exact False.elim (hc_ne hc0)
    | inr hdiff => exact r_sub_eq_zero_iff hdiff

/-- **Exact Orthogonal Projection & Maximum-Likelihood / Least-Squares Optimality (`decodeReadings`):**
    Whenever `invScale * (2^k ‖A‖²) = 1`, let `X̂ := decodeReadings k A invScale Y`. Then:
    1. **Pythagorean energy split (`C ⊕_⊥ C^⊥`):**
       `∑_s ‖Y_s‖² = 2^k ‖A‖² ‖X̂‖² + ∑_s ‖Y_s - O_s(A) X̂‖²`.
    2. **Exact least-squares optimality over ALL candidates `V` (even on zero divisors!):**
       `∑_s ‖Y_s - O_s(A) V‖² = ∑_s ‖Y_s - O_s(A) X̂‖² + 2^k ‖A‖² ‖X̂ - V‖²`. -/
theorem decodeReadings_pythagorean_and_least_squares {R : Type} [CommRing R] (k : Nat)
    (A : CD R (k + 3)) (invScale : R) (Y : ObsSign k → CD R (k + 3))
    (hinv : invScale * (pow2R k * cdNormSq A) = 1) :
    let Xhat := decodeReadings k A invScale Y
    ringSum ((allObsSigns k).map fun s => cdNormSq (Y s)) =
      (pow2R k * cdNormSq A) * cdNormSq Xhat +
      ringSum ((allObsSigns k).map fun s => cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) Xhat))) ∧
    (∀ V : CD R (k + 3),
      ringSum ((allObsSigns k).map fun s => cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) V))) =
        ringSum ((allObsSigns k).map fun s => cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) Xhat))) +
        (pow2R k * cdNormSq A) * cdNormSq (cdSub Xhat V)) := by
  dsimp only
  let c := pow2R k * cdNormSq A
  let Δ := cdListSum ((allObsSigns k).map fun s => cdMul (cdConj (mkObserver s A)) (Y s))
  let Xhat := decodeReadings k A invScale Y
  have hres_scale : ∀ s : ObsSign k,
      cdSub (Y s) (cdMul (mkObserver s A) Xhat) =
      cdScale invScale (cdSub (cdScale c (Y s)) (cdMul (mkObserver s A) Δ)) := by
    intro s
    have hX : Xhat = cdScale invScale Δ := rfl
    rw [hX, cdSub_eq_add_neg, cdSub_eq_add_neg, cdScale_add_right, cdScale_neg,
        ← cdScale_mul, hinv, cdScale_one, cdMul_scale_right]
  have horth : ∀ w : CD R (k + 3),
      ringSum ((allObsSigns k).map fun s =>
        cdDot (cdMul (mkObserver s A) w) (cdSub (Y s) (cdMul (mkObserver s A) Xhat))) = 0 := by
    intro w
    have ht : ∀ s : ObsSign k,
        cdDot (cdMul (mkObserver s A) w) (cdSub (Y s) (cdMul (mkObserver s A) Xhat)) =
        invScale * cdDot (cdMul (mkObserver s A) w) (cdSub (cdScale c (Y s)) (cdMul (mkObserver s A) Δ)) := by
      intro s; rw [hres_scale s, cdDot_scale_right0]
    rw [list_map_congr0 (allObsSigns k) _ _ ht, ringSum_scale,
        channel_residual_orth_codeword k A w Y]
    ring0
  have hls : ∀ V : CD R (k + 3),
      ringSum ((allObsSigns k).map fun s => cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) V))) =
        ringSum ((allObsSigns k).map fun s => cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) Xhat))) +
        c * cdNormSq (cdSub Xhat V) := by
    intro V
    have hsplit : ∀ s : ObsSign k,
        cdSub (Y s) (cdMul (mkObserver s A) V) =
        cdAdd (cdSub (Y s) (cdMul (mkObserver s A) Xhat))
              (cdMul (mkObserver s A) (cdSub Xhat V)) := by
      intro s
      rw [cdMul_sub_right, cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg,
          cdAdd_assoc, ← cdAdd_assoc (cdNeg (cdMul (mkObserver s A) Xhat)),
          cdAdd_comm (cdNeg (cdMul (mkObserver s A) Xhat)), cdAdd_neg_cancel, cdAdd_zero_left]
    have hterm : ∀ s : ObsSign k,
        cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) V)) =
        cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) Xhat)) +
        2 * cdDot (cdMul (mkObserver s A) (cdSub Xhat V))
                  (cdSub (Y s) (cdMul (mkObserver s A) Xhat)) +
        cdNormSq (cdMul (mkObserver s A) (cdSub Xhat V)) := by
      intro s
      rw [hsplit s, cdNormSq_add_eq, cdDot_comm (cdSub (Y s) _)]
    rw [list_map_congr0 (allObsSigns k) _ _ hterm, ringSum_add, ringSum_add, ringSum_scale,
        horth (cdSub Xhat V), (tower_norm_conservation_all k A (cdSub Xhat V)).1]
    ring0
  refine ⟨?_, hls⟩
  have h0 := hls cdZero
  have hsub0 : ∀ s : ObsSign k, cdNormSq (cdSub (Y s) (cdMul (mkObserver s A) cdZero)) = cdNormSq (Y s) := by
    intro s; rw [cdMul_zero_right, cdSub_zero_right]
  rw [list_map_congr0 (allObsSigns k) _ _ hsub0, cdSub_zero_right] at h0
  rw [h0]; ring0

/-- **Walsh–Hadamard Block Expansion of Every Sign-Flipped Observer (ALL `k : Nat`, ANY Ring `R`):**
    Every scheduled observer `O_s(A)` expands identically as the Walsh–Hadamard superposition
    of the `2^k` embedded `8D` octonionic blocks of `A`:
      `∑_j χ_s(j) • E_j(a_j) = O_s(A)`. -/
theorem observer_eq_hadamard_blocks {R : Type} [CommRing R] :
    (k : Nat) → (s : ObsSign k) → (A : CD R (k + 3)) →
    cdListSum ((allObsSigns k).map fun j =>
      cdScale (hadamardWeight s j) (cdEmbedBlock j (cdGetBlock j A))) =
      mkObserver s A := by
  intro k s
  induction s with
  | base =>
      intro A
      change cdAdd (cdScale (1 : R) A) cdZero = A
      rw [cdScale_one, cdAdd_zero_right]
  | flip sb sr ih =>
      rename_i k
      intro (a, b)
      rw [allObsSigns, list_map_append0, cdListSum_append, list_map_map0, list_map_map0]
      have hL : ∀ jr : ObsSign k,
          cdScale (hadamardWeight (.flip sb sr) (.flip false jr))
                  (cdEmbedBlock (.flip false jr) (cdGetBlock (.flip false jr) (a, b))) =
            ((cdScale (hadamardWeight sr jr) (cdEmbedBlock jr (cdGetBlock jr a)), cdZero) : CD R ((k + 3) + 1)) := by
        intro jr
        have hw : hadamardWeight (R := R) (.flip sb sr) (.flip false jr) = hadamardWeight sr jr := by
          cases sb <;> (change (1 : R) * hadamardWeight sr jr = hadamardWeight sr jr; ring0)
        rw [hw]
        change (cdScale (hadamardWeight sr jr) (cdEmbedBlock jr (cdGetBlock jr a)),
                cdScale (hadamardWeight sr jr) cdZero) = _
        rw [cdScale_cdZero]
      rw [list_map_congr0 (allObsSigns k) _ _ hL, cdListSum_pair, ih a, cdListSum_zeros0]
      cases sb with
      | false =>
          have hR : ∀ jr : ObsSign k,
              cdScale (hadamardWeight (.flip false sr) (.flip true jr))
                      (cdEmbedBlock (.flip true jr) (cdGetBlock (.flip true jr) (a, b))) =
                ((cdZero, cdScale (hadamardWeight sr jr) (cdEmbedBlock jr (cdGetBlock jr b))) : CD R ((k + 3) + 1)) := by
            intro jr
            have hw : hadamardWeight (R := R) (.flip false sr) (.flip true jr) = hadamardWeight sr jr := by
              change (1 : R) * hadamardWeight sr jr = hadamardWeight sr jr; ring0
            rw [hw]
            change (cdScale (hadamardWeight sr jr) cdZero,
                    cdScale (hadamardWeight sr jr) (cdEmbedBlock jr (cdGetBlock jr b))) = _
            rw [cdScale_cdZero]
          rw [list_map_congr0 (allObsSigns k) _ _ hR, cdListSum_pair, ih b, cdListSum_zeros0]
          change (cdAdd (mkObserver sr a) cdZero, cdAdd cdZero (mkObserver sr b)) =
                 (mkObserver sr a, mkObserver sr b)
          rw [cdAdd_zero_right, cdAdd_zero_left]
      | true =>
          have hR : ∀ jr : ObsSign k,
              cdScale (hadamardWeight (.flip true sr) (.flip true jr))
                      (cdEmbedBlock (.flip true jr) (cdGetBlock (.flip true jr) (a, b))) =
                ((cdZero, cdScale (-1 : R) (cdScale (hadamardWeight sr jr)
                  (cdEmbedBlock jr (cdGetBlock jr b)))) : CD R ((k + 3) + 1)) := by
            intro jr
            have hw : hadamardWeight (R := R) (.flip true sr) (.flip true jr) = (-1 : R) * hadamardWeight sr jr := rfl
            rw [hw]
            change (cdScale ((-1 : R) * hadamardWeight sr jr) cdZero,
                    cdScale ((-1 : R) * hadamardWeight sr jr) (cdEmbedBlock jr (cdGetBlock jr b))) = _
            rw [cdScale_cdZero, ← cdScale_mul]
          rw [list_map_congr0 (allObsSigns k) _ _ hR, cdListSum_pair, cdListSum_scale, ih b, cdListSum_zeros0]
          have hneg1 : cdScale (-1 : R) (mkObserver sr b) = cdNeg (mkObserver sr b) := by
            rw [cdScale_neg_left0, cdScale_one]
          rw [hneg1]
          change (cdAdd (mkObserver sr a) cdZero, cdAdd cdZero (cdNeg (mkObserver sr b))) =
                 (mkObserver sr a, cdNeg (mkObserver sr b))
          rw [cdAdd_zero_right, cdAdd_zero_left]

/-- **Exact Walsh–Hadamard Involution Across All Depths (ALL `k, m : Nat`, ANY Ring `R`):**
    Applying the Walsh–Hadamard transform twice recovers every signal `f t` scaled by `2^k`:
      `∑_j χ_t(j) • (∑_s χ_s(j) • f s) = 2^k • f t`. -/
theorem hadamard_involution {R : Type} [CommRing R] {m : Nat} :
    (k : Nat) → (t : ObsSign k) → (f : ObsSign k → CD R m) →
    cdListSum ((allObsSigns k).map fun j =>
      cdScale (hadamardWeight t j)
        (cdListSum ((allObsSigns k).map fun s => cdScale (hadamardWeight s j) (f s)))) =
      cdScale (pow2R k) (f t) := by
  intro k t
  induction t with
  | base =>
      intro f
      change cdAdd (cdScale (1 : R) (cdAdd (cdScale (1 : R) (f .base)) cdZero)) cdZero =
             cdScale (1 : R) (f .base)
      rw [cdAdd_zero_right, cdAdd_zero_right, cdScale_one]
  | flip tb tr ih =>
      rename_i k
      intro f
      let P : ObsSign k → CD R m := fun jr =>
        cdListSum ((allObsSigns k).map fun sr => cdScale (hadamardWeight sr jr) (f (.flip false sr)))
      let Q : ObsSign k → CD R m := fun jr =>
        cdListSum ((allObsSigns k).map fun sr => cdScale (hadamardWeight sr jr) (f (.flip true sr)))
      have hinner0 : ∀ jr : ObsSign k,
          cdListSum ((allObsSigns (k + 1)).map fun s => cdScale (hadamardWeight s (.flip false jr)) (f s)) =
            cdAdd (P jr) (Q jr) := by
        intro jr
        rw [allObsSigns, list_map_append0, cdListSum_append, list_map_map0, list_map_map0]
        have h0 : ∀ sr : ObsSign k,
            cdScale (hadamardWeight (.flip false sr) (.flip false jr)) (f (.flip false sr)) =
            cdScale (hadamardWeight sr jr) (f (.flip false sr)) := by
          intro sr; congr 1; change (1 : R) * hadamardWeight sr jr = hadamardWeight sr jr; ring0
        have h1 : ∀ sr : ObsSign k,
            cdScale (hadamardWeight (.flip true sr) (.flip false jr)) (f (.flip true sr)) =
            cdScale (hadamardWeight sr jr) (f (.flip true sr)) := by
          intro sr; congr 1; change (1 : R) * hadamardWeight sr jr = hadamardWeight sr jr; ring0
        rw [list_map_congr0 (allObsSigns k) _ _ h0, list_map_congr0 (allObsSigns k) _ _ h1]
      have hinner1 : ∀ jr : ObsSign k,
          cdListSum ((allObsSigns (k + 1)).map fun s => cdScale (hadamardWeight s (.flip true jr)) (f s)) =
            cdAdd (P jr) (cdNeg (Q jr)) := by
        intro jr
        rw [allObsSigns, list_map_append0, cdListSum_append, list_map_map0, list_map_map0]
        have h0 : ∀ sr : ObsSign k,
            cdScale (hadamardWeight (.flip false sr) (.flip true jr)) (f (.flip false sr)) =
            cdScale (hadamardWeight sr jr) (f (.flip false sr)) := by
          intro sr; congr 1; change (1 : R) * hadamardWeight sr jr = hadamardWeight sr jr; ring0
        have h1 : ∀ sr : ObsSign k,
            cdScale (hadamardWeight (.flip true sr) (.flip true jr)) (f (.flip true sr)) =
            cdScale (-1 : R) (cdScale (hadamardWeight sr jr) (f (.flip true sr))) := by
          intro sr
          have hw : hadamardWeight (R := R) (.flip true sr) (.flip true jr) = (-1 : R) * hadamardWeight sr jr := rfl
          rw [hw, ← cdScale_mul]
        rw [list_map_congr0 (allObsSigns k) _ _ h0, list_map_congr0 (allObsSigns k) _ _ h1,
            cdListSum_scale, cdScale_neg_left0, cdScale_one]
      let H : ObsSign (k + 1) → CD R m := fun j =>
        cdListSum ((allObsSigns (k + 1)).map fun s => cdScale (hadamardWeight s j) (f s))
      change cdListSum ((allObsSigns (k + 1)).map fun j => cdScale (hadamardWeight (.flip tb tr) j) (H j)) = _
      rw [allObsSigns, list_map_append0, cdListSum_append, list_map_map0, list_map_map0, ← cdListSum_add]
      cases tb with
      | false =>
          have hpair : ∀ jr : ObsSign k,
              cdAdd (cdScale (hadamardWeight (.flip false tr) (.flip false jr)) (H (.flip false jr)))
                    (cdScale (hadamardWeight (.flip false tr) (.flip true jr)) (H (.flip true jr))) =
                cdScale (2 : R) (cdScale (hadamardWeight tr jr) (P jr)) := by
            intro jr
            have hw0 : hadamardWeight (R := R) (.flip false tr) (.flip false jr) = hadamardWeight tr jr := by
              change (1 : R) * hadamardWeight tr jr = hadamardWeight tr jr; ring0
            have hw1 : hadamardWeight (R := R) (.flip false tr) (.flip true jr) = hadamardWeight tr jr := by
              change (1 : R) * hadamardWeight tr jr = hadamardWeight tr jr; ring0
            change cdAdd (cdScale _ (cdListSum ((allObsSigns (k + 1)).map fun s =>
                               cdScale (hadamardWeight s (.flip false jr)) (f s))))
                         (cdScale _ (cdListSum ((allObsSigns (k + 1)).map fun s =>
                               cdScale (hadamardWeight s (.flip true jr)) (f s)))) = _
            rw [hinner0 jr, hinner1 jr, hw0, hw1, cdScale_add_right, cdScale_add_right, cdScale_neg,
                cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_zero_right, cdScale_two]
          rw [list_map_congr0 (allObsSigns k) _ _ hpair, cdListSum_scale,
              ih (fun sr => f (.flip false sr)), ← cdScale_mul]
          rfl
      | true =>
          have hpair : ∀ jr : ObsSign k,
              cdAdd (cdScale (hadamardWeight (.flip true tr) (.flip false jr)) (H (.flip false jr)))
                    (cdScale (hadamardWeight (.flip true tr) (.flip true jr)) (H (.flip true jr))) =
                cdScale (2 : R) (cdScale (hadamardWeight tr jr) (Q jr)) := by
            intro jr
            have hw0 : hadamardWeight (R := R) (.flip true tr) (.flip false jr) = hadamardWeight tr jr := by
              change (1 : R) * hadamardWeight tr jr = hadamardWeight tr jr; ring0
            have hw1 : hadamardWeight (R := R) (.flip true tr) (.flip true jr) = -hadamardWeight tr jr := by
              change (-1 : R) * hadamardWeight tr jr = -hadamardWeight tr jr; ring0
            change cdAdd (cdScale _ (cdListSum ((allObsSigns (k + 1)).map fun s =>
                               cdScale (hadamardWeight s (.flip false jr)) (f s))))
                         (cdScale _ (cdListSum ((allObsSigns (k + 1)).map fun s =>
                               cdScale (hadamardWeight s (.flip true jr)) (f s)))) = _
            rw [hinner0 jr, hinner1 jr, hw0, hw1, cdScale_neg_left0, cdScale_add_right,
                cdScale_add_right, cdScale_neg, cdNeg_add, cdNeg_neg,
                cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_zero_left, cdScale_two]
          rw [list_map_congr0 (allObsSigns k) _ _ hpair, cdListSum_scale,
              ih (fun sr => f (.flip true sr)), ← cdScale_mul]
          rfl

private theorem decodeAnyBlock_congr0 {R : Type} [CommRing R] (k : Nat) (j : ObsSign k)
    (A : CD R (k + 3)) (invS : R) (f g : ObsSign k → CD R (k + 3))
    (h : ∀ s, f s = g s) :
    decodeAnyBlock k j A invS f = decodeAnyBlock k j A invS g := by
  dsimp only [decodeAnyBlock]
  rw [list_map_congr0 (allObsSigns k) _ _ (fun s => congrArg (cdScale (hadamardWeight s j)) (h s))]

/-- **Complete Multi-Block Syndrome Characterization (ALL `k : Nat`, ANY Ring `R`):**
    Whenever every `8D` octonionic block `a_j` of `A` is invertible (`inv j * (2^k ‖a_j‖²) = 1`),
    all cross-block syndromes vanish on an error `E` **if and only if** `E` is itself a coherent
    codeword `E_s = O_s(A) · Δ`. Zero false positives, zero undetected non-codeword corruptions. -/
theorem all_blockSyndromes_zero_iff_codeword {R : Type} [CommRing R] (k : Nat)
    (A : CD R (k + 3)) (inv : ObsSign k → R)
    (hinv : ∀ j : ObsSign k, inv j * (pow2R k * cdNormSq (cdGetBlock j A)) = 1)
    (E : ObsSign k → CD R (k + 3)) :
    (∀ j₁ j₂ : ObsSign k, blockSyndrome k j₁ j₂ A (inv j₁) (inv j₂) E = cdZero) ↔
      ∃ Δ : CD R (k + 3), ∀ s : ObsSign k, E s = cdMul (mkObserver s A) Δ := by
  constructor
  · intro hall
    let j0 := plainSign k
    let Δ := decodeAnyBlock k j0 A (inv j0) E
    refine ⟨Δ, ?_⟩
    have hblock : ∀ j : ObsSign k,
        cdListSum ((allObsSigns k).map fun s => cdScale (hadamardWeight s j) (E s)) =
          cdScale (pow2R k) (cdMul (cdEmbedBlock j (cdGetBlock j A)) Δ) := by
      intro j
      have hDj : decodeAnyBlock k j A (inv j) E = Δ := cdSub_eq_zero_imp (hall j j0)
      let H := cdListSum ((allObsSigns k).map fun s => cdScale (hadamardWeight s j) (E s))
      have hmul := congrArg (fun z => cdScale (pow2R k) (cdMul (cdEmbedBlock j (cdGetBlock j A)) z)) hDj
      dsimp only [decodeAnyBlock] at hmul
      rw [cdMul_scale_right, (embedBlock_alternativity_cancel k j (cdGetBlock j A) H).2.1,
          ← cdScale_mul, ← cdScale_mul] at hmul
      have h1 : pow2R k * inv j * cdNormSq (cdGetBlock j A) = 1 := by
        have hr : pow2R k * inv j * cdNormSq (cdGetBlock j A) =
                  inv j * (pow2R k * cdNormSq (cdGetBlock j A)) := by ring0
        rw [hr, hinv j]
      rw [h1, cdScale_one] at hmul
      exact hmul
    have hinv2 : (inv j0 * cdNormSq (cdGetBlock j0 A)) * pow2R k = 1 := by
      have hr : (inv j0 * cdNormSq (cdGetBlock j0 A)) * pow2R k =
                inv j0 * (pow2R k * cdNormSq (cdGetBlock j0 A)) := by ring0
      rw [hr, hinv j0]
    intro s
    have hinvH := hadamard_involution k s E
    have hrhs :
        cdListSum ((allObsSigns k).map fun j =>
          cdScale (hadamardWeight s j)
            (cdListSum ((allObsSigns k).map fun t => cdScale (hadamardWeight t j) (E t)))) =
        cdScale (pow2R k) (cdMul (mkObserver s A) Δ) := by
      have hstep : ∀ j : ObsSign k,
          cdScale (hadamardWeight s j)
            (cdListSum ((allObsSigns k).map fun t => cdScale (hadamardWeight t j) (E t))) =
          cdScale (pow2R k) (cdMul (cdScale (hadamardWeight s j) (cdEmbedBlock j (cdGetBlock j A))) Δ) := by
        intro j
        rw [hblock j, cdMul_scale_left, ← cdScale_mul, ← cdScale_mul]
        congr 1; ring0
      rw [list_map_congr0 (allObsSigns k) _ _ hstep, cdListSum_scale,
          ← list_map_map0 (fun u => cdMul u Δ), ← cdListSum_mul_right,
          observer_eq_hadamard_blocks k s A]
    have heq2 : cdScale (pow2R k) (E s) = cdScale (pow2R k) (cdMul (mkObserver s A) Δ) :=
      hinvH.symm.trans hrhs
    have hcancel := congrArg (cdScale (inv j0 * cdNormSq (cdGetBlock j0 A))) heq2
    rw [← cdScale_mul, ← cdScale_mul, hinv2, cdScale_one, cdScale_one] at hcancel
    exact hcancel
  · rintro ⟨Δ, hΔ⟩ j₁ j₂
    dsimp only [blockSyndrome]
    rw [decodeAnyBlock_congr0 k j₁ A (inv j₁) E _ hΔ,
        decodeAnyBlock_congr0 k j₂ A (inv j₂) E _ hΔ]
    exact blockSyndrome_noiseless_eq_zero k j₁ j₂ A Δ (inv j₁) (inv j₂) (hinv j₁) (hinv j₂)

/-- **The Irreducibility–Uncheckability Duality (ALL `k : Nat`, ANY Ring `R`):**
    For any reference `A` with invertible `8D` blocks and any view `s*`, there exists a
    nonzero single-view corruption supported strictly on `s*` that escapes ALL cross-block
    syndromes **if and only if** view `s*` is strictly necessary for noiseless recovery
    (there exists a nonzero state `Δ` seen *exclusively* by `s*`).
    In short: **irreducibility (sole witness) and uncheckability are the exact same subspace.** -/
theorem irreducibility_uncheckability_duality {R : Type} [CommRing R] (k : Nat)
    (A : CD R (k + 3)) (inv : ObsSign k → R)
    (hinv : ∀ j : ObsSign k, inv j * (pow2R k * cdNormSq (cdGetBlock j A)) = 1)
    (s_star : ObsSign k) :
    (∃ E : ObsSign k → CD R (k + 3),
        E s_star ≠ cdZero ∧
        (∀ s : ObsSign k, s ≠ s_star → E s = cdZero) ∧
        (∀ j₁ j₂ : ObsSign k, blockSyndrome k j₁ j₂ A (inv j₁) (inv j₂) E = cdZero)) ↔
    (∃ Δ : CD R (k + 3),
        Δ ≠ cdZero ∧
        cdMul (mkObserver s_star A) Δ ≠ cdZero ∧
        (∀ s : ObsSign k, s ≠ s_star → cdMul (mkObserver s A) Δ = cdZero)) := by
  constructor
  · rintro ⟨E, hne, hsupp, hsyn⟩
    obtain ⟨Δ, hΔ⟩ := (all_blockSyndromes_zero_iff_codeword k A inv hinv E).mp hsyn
    refine ⟨Δ, ?_, ?_, ?_⟩
    · intro h0
      apply hne
      rw [hΔ s_star, h0, cdMul_zero_right]
    · rw [← hΔ s_star]; exact hne
    · intro s hs; rw [← hΔ s]; exact hsupp s hs
  · rintro ⟨Δ, _, hsee, hblind⟩
    refine ⟨fun s => cdMul (mkObserver s A) Δ, hsee, hblind, ?_⟩
    exact (all_blockSyndromes_zero_iff_codeword k A inv hinv _).mpr ⟨Δ, fun _ => rfl⟩

/-- **Complete Single-View Error Detection Whenever a View Is Redundant:**
    If the remaining `2^k - 1` views already determine every state `Δ` jointly (for instance,
    whenever `A` is any generic non-zero-divisor reference), then NO nonzero single-view
    corruption on `s*` can ever evade the multi-block syndrome check. -/
theorem redundant_view_catches_all_single_view_corruption {R : Type} [CommRing R] (k : Nat)
    (A : CD R (k + 3)) (inv : ObsSign k → R)
    (hinv : ∀ j : ObsSign k, inv j * (pow2R k * cdNormSq (cdGetBlock j A)) = 1)
    (s_star : ObsSign k)
    (hred : ∀ Δ : CD R (k + 3), (∀ s : ObsSign k, s ≠ s_star → cdMul (mkObserver s A) Δ = cdZero) → Δ = cdZero)
    (E : ObsSign k → CD R (k + 3))
    (hsupp : ∀ s : ObsSign k, s ≠ s_star → E s = cdZero)
    (hclean : ∀ j₁ j₂ : ObsSign k, blockSyndrome k j₁ j₂ A (inv j₁) (inv j₂) E = cdZero) :
    E s_star = cdZero := by
  obtain ⟨Δ, hΔ⟩ := (all_blockSyndromes_zero_iff_codeword k A inv hinv E).mp hclean
  have hΔ0 : Δ = cdZero := hred Δ (fun s hs => (hΔ s).symm.trans (hsupp s hs))
  rw [hΔ s_star, hΔ0, cdMul_zero_right]

end IdentityGenerator.NoisyChannel
