import IdentityGenerator.IntegerLaws
import IdentityGenerator.RelationalLaws
import IdentityGenerator.ConstructiveRing

/-!
# Layer 2 — Minimum to Recover One Distinction (`J`, the Closed Measurement Frame)

Layer 1 established that existence is interaction and coherence requires directionality:
whenever you name a single thing, you silently hold an **orthogonal reference** fixed.
This module proves the **minimum** structure needed to recover identity for **one
distinction** (before interaction order or multi-body context enter): the **quarter-turn
`J (a, b) = (-b, a)`** (`J² = -I`, `J⁴ = I`) on `Pair R := R × R`.

Every compiler (`compileBool`, `compileMulti`, `compileTuringStep`) is directly executable (no `Classical.choose`):

1. **Unique Minimum Admissible Order (`k = 4`; `1`, `S⁰`, and `C₃` Fail):**
   - `trivial_no_distinction`: A 1-state world (`Unit`) cannot make any distinction.
   - `S0_cannot_compute_nand/and/or/nor`: 1D binary (`S⁰ = {+1, -1}`, order 2) has
     `(+1)² = (-1)² = +1`, collapsing `(0,0)` and `(1,1)` under every encoding and
     readout so it is trapped in `XOR` parity.
   - `C3_has_no_opposition`: Order-3 rotation (`C₃`) breaks `(0,0)=(1,1)` but lacks
     exact opposition (`-1`).
   - `quarter_turn_unique_min_order`: On any cyclic step space `Fin k`, having
     (i) distinction (`∃ g ≠ 0`), (ii) non-collapsing composition (`∃ g ≠ 0, g+g ≠ 0`),
     and (iii) exact opposition (`∃ m ≠ 0, m+m = 0`) holds **iff `4 ≤ k ∧ k % 2 = 0`** —
     whose unique minimum admissible order is **`k = 4`** (`J`).

2. **The Closed Measurement Frame, Linearization & Forced Complex Multiplication:**
   - `J_orthogonal`, `J_preserves_norm`, `J_sq_neg`, `J_fourth_id`.
   - `measurement_frame_exact`: Any unit reference `e` (`‖e‖² = 1`) and its quarter-turn
     `J e` form an exact orthonormal measurement frame decomposing every state
     `x = ⟨e, x⟩ e + ⟨J e, x⟩ (J e)` with exact Parseval conservation
     `‖x‖² = ⟨e, x⟩² + ⟨J e, x⟩²`.
   - `sphere_linearization_expansion`, `sphere_linearization_iff_perpendicular`,
     `tangent_uniquely_quarterTurn`: First-order norm preservation on `S¹`
     (`‖e + ε v‖² = ‖e‖² + ε² ‖v‖²`) holds **iff** `v ⊥ e`, and every tangent direction
     at unit `e` is uniquely `v = ⟨J e, v⟩ • (J e)` — unifying algebraic `J` with geometric
     linearization (`T_e S¹ = span(J e)`).
   - `quarter_turn_forces_complex_mul` & `brahmagupta_fibonacci`: Requiring unit `(1, 0)`
     and `J² = -I` uniquely forces complex multiplication and norm preservation.
   - `iterLoop_add`, `iterLoop_mul`, `quarterTurn_completed_laps`: Counting = completed
     `J⁴` loop returns, addition = sequential concatenation, multiplication = nested loops.

3. **Constructive Operational Universality (Executable Compilers):**
   - Encoding `0 ↦ (1, 0)` and `1 ↦ (0, 1)`, composing via `complexMul`, and reading
     opposition (`Re < 0`) natively implements `AND` and `NAND`.
   - `compileBool`, `compileMulti`, `compileTuringStep`: Constructively compiles EVERY
     finite Boolean function, EVERY multi-output map, and EVERY finite-state / Turing
     machine transition table directly into pure quarter-turn `J`-circuits!
-/

namespace IdentityGenerator.QuarterTurn

attribute [local instance 2000] IdentityGenerator.IntegerLaws.ring

open Lean.Grind IdentityGenerator.ConstructiveRing

abbrev Pair (R : Type) := R × R

def pairAdd {R : Type} [CommRing R] (u v : Pair R) : Pair R :=
  (u.1 + v.1, u.2 + v.2)

def pairNeg {R : Type} [CommRing R] (v : Pair R) : Pair R :=
  (-v.1, -v.2)

def pairScale {R : Type} [CommRing R] (c : R) (v : Pair R) : Pair R :=
  (c * v.1, c * v.2)

def pairDot {R : Type} [CommRing R] (u v : Pair R) : R :=
  u.1 * v.1 + u.2 * v.2

def pairNormSq {R : Type} [CommRing R] (v : Pair R) : R :=
  pairDot v v

/-- The quarter-turn generator (`90°` perpendicular step, algebraic form of `i`). -/
def J {R : Type} [CommRing R] (v : Pair R) : Pair R :=
  (-v.2, v.1)

/-! ## 1. Unique Order-4 Minimality (`1`, `S⁰`, `C₃` Fail; `k = 4` Is Unique Minimum) -/

/-- A 1-element world (`Unit`) has zero distinguishability. -/
theorem trivial_no_distinction (e : Bool → Unit) : e false = e true := by
  cases e false; cases e true; rfl

/-- The 1D unit sphere `S⁰ = {+1, -1}` (binary sign group). -/
abbrev S0Sign := { s : Int // s = 1 ∨ s = -1 }

def s0Mul (a b : S0Sign) : S0Sign :=
  ⟨a.1 * b.1, by
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;> rw [ha, hb]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

theorem s0Mul_self_eq_one (s : S0Sign) : s0Mul s s = ⟨1, Or.inl rfl⟩ := by
  apply Subtype.ext
  change s.1 * s.1 = 1
  rcases s.2 with h | h <;> (rw [h]; rfl)

/-- Under ANY encoding `e : Bool → S⁰` and ANY readout `r : S⁰ → Bool`,
    `(false, false)` and `(true, true)` collide identically (`(+1)² = (-1)² = +1`). -/
theorem S0_cannot_separate_diag (e : Bool → S0Sign) (r : S0Sign → Bool) :
    r (s0Mul (e false) (e false)) = r (s0Mul (e true) (e true)) := by
  rw [s0Mul_self_eq_one, s0Mul_self_eq_one]

theorem S0_cannot_compute_nand :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = !(a && b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

theorem S0_cannot_compute_and :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = (a && b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

theorem S0_cannot_compute_or :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = (a || b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

theorem S0_cannot_compute_nor :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = !(a || b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

-- The default proof of nonzero successor invokes propositional extensionality.
local instance nonzeroSucc (n : Nat) : NeZero (Nat.succ n) := ⟨fun h => Nat.noConfusion h⟩

/-- Order-3 rotations (`C₃`) lack exact opposition (`-1`). -/
theorem C3_has_no_opposition : ¬ ∃ x : Fin 3, x ≠ 0 ∧ x + x = 0 := by
  rintro ⟨⟨v, hv⟩, hne, hsum⟩
  cases v with
  | zero => exact hne (Fin.ext rfl)
  | succ v1 =>
      cases v1 with
      | zero =>
          have hval : (1 + 1) % 3 = 0 := congrArg Fin.val hsum
          exact Nat.noConfusion hval
      | succ v2 =>
          cases v2 with
          | zero =>
              have hval : (2 + 2) % 3 = 0 := congrArg Fin.val hsum
              exact Nat.noConfusion hval
          | succ v3 =>
              exact Nat.not_lt_zero _
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

/-- Operational requirements directly on a cyclic step group of order `k`:
    1. Distinction: a non-identity step exists (`0 < g < k`).
    2. Symmetry-breaking composition: a non-identity step does not immediately
       collapse back to identity on self-composition (`(g + g) % k ≠ 0`, avoiding `S⁰` collapse).
    3. Exact opposition: an exact involution exists (`0 < m < k` with `(m + m) % k = 0`). -/
def HasCyclicDistinction (k : Nat) : Prop :=
  ∃ g : Nat, 0 < g ∧ g < k

def HasNonCollapsingStep (k : Nat) : Prop :=
  ∃ g : Nat, 0 < g ∧ g < k ∧ (g + g) % k ≠ 0

def HasCyclicOpposition (k : Nat) : Prop :=
  ∃ m : Nat, 0 < m ∧ m < k ∧ (m + m) % k = 0

/-- **Unique Order-4 Minimality Theorem (Zero Hand-Fed Inequalities):**
    Distinction + non-collapsing composition + exact opposition hold simultaneously
    **if and only if `4 ≤ k ∧ k % 2 = 0`**, whose unique minimum is **`k = 4`** (`J`). -/
theorem quarter_turn_unique_min_order (k : Nat) :
    (HasCyclicDistinction k ∧ HasNonCollapsingStep k ∧ HasCyclicOpposition k) ↔
      (4 ≤ k ∧ k % 2 = 0) := by
  constructor
  · rintro ⟨_, ⟨g, hg0, hgk, hgnc⟩, ⟨m, hm0, hmk, hmod⟩⟩
    have h2m : m + m = k := by
      have hdm := nat_div_add_mod (m + m) k
      rw [hmod, Nat.add_zero] at hdm
      match hq : (m + m) / k with
      | 0 =>
          rw [hq, Nat.mul_zero] at hdm
          have h0 : 0 < m + m := Nat.lt_of_lt_of_le hm0 (Nat.le_add_right m m)
          rw [← hdm] at h0
          exact False.elim (Nat.not_lt_zero _ h0)
      | 1 =>
          rw [hq, Nat.mul_one] at hdm
          exact hdm.symm
      | r + 2 =>
          rw [hq] at hdm
          have hle : k + k ≤ k * (r + 2) := by
            change k + k ≤ (k * r + k) + k
            exact Nat.add_le_add_right (Nat.le_add_left k (k * r)) k
          have hlt : m + m < k + k := Nat.add_lt_add hmk hmk
          rw [← hdm] at hlt
          exact False.elim (nat_not_le_of_lt hlt hle)
    have heven : k % 2 = 0 := by
      rw [← h2m]; exact nat_double_mod_two m
    have hk4 : 4 ≤ k := by
      match m, hm0, h2m with
      | 0, hm0, _ => exact False.elim (Nat.not_lt_zero _ hm0)
      | 1, _, h2m =>
          have hk2 : k = 2 := h2m.symm
          rw [hk2] at hgk hgnc
          have hg1 : g = 1 := Nat.eq_of_le_of_lt_succ hg0 hgk
          rw [hg1] at hgnc
          exact False.elim (hgnc rfl)
      | r + 2, _, h2m =>
          rw [← h2m]
          have h2le : 2 ≤ r + 2 := Nat.le_add_left 2 r
          exact Nat.add_le_add h2le h2le
    exact ⟨hk4, heven⟩
  · rintro ⟨hk4, heven⟩
    have h1lt : 1 < k := Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hk4
    have h2lt : 2 < k := Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hk4
    have hdm := nat_div_add_mod k 2
    rw [heven, Nat.add_zero] at hdm
    have hsum : k / 2 + k / 2 = k := by
      have h2mul : 2 * (k / 2) = k / 2 + k / 2 := by
        rw [Nat.mul_comm]; change k / 2 * 1 + k / 2 = k / 2 + k / 2; rw [Nat.mul_one]
      rw [← h2mul]; exact hdm
    have hm0 : 0 < k / 2 := by
      cases hq : k / 2 with
      | zero =>
          rw [hq] at hsum
          rw [← hsum] at hk4
          exact False.elim (Nat.not_lt_zero _ hk4)
      | succ _ => exact Nat.zero_lt_succ _
    have hmk : k / 2 < k := by
      have hlt : k / 2 < k / 2 + k / 2 := Nat.add_lt_add_left hm0 (k / 2)
      rw [hsum] at hlt
      exact hlt
    refine ⟨⟨1, Nat.zero_lt_succ 0, h1lt⟩,
            ⟨1, Nat.zero_lt_succ 0, h1lt, ?_⟩,
            ⟨k / 2, hm0, hmk, ?_⟩⟩
    · rw [nat_mod_eq_of_lt h2lt]
      intro h; exact Nat.noConfusion h
    · rw [hsum, nat_mod_self]

theorem quarter_turn_order_four_is_least (k : Nat)
    (h : HasCyclicDistinction k ∧ HasNonCollapsingStep k ∧ HasCyclicOpposition k) :
    4 ≤ k :=
  ((quarter_turn_unique_min_order k).mp h).1

/-! ## 2. The Four Fundamental Laws of `J` & Exact Measurement Frame -/

/-- Perpendicularity: moving along `J v` has zero projection along `v`. -/
theorem J_orthogonal {R : Type} [CommRing R] (v : Pair R) :
    pairDot v (J v) = 0 := by
  dsimp only [pairDot, J]; ring0

/-- Identity preservation: a quarter-turn preserves squared length. -/
theorem J_preserves_norm {R : Type} [CommRing R] (v : Pair R) :
    pairNormSq (J v) = pairNormSq v := by
  dsimp only [pairNormSq, pairDot, J]; ring0

/-- Two perpendicular steps produce exact opposition (`J² = -I`, `i² = -1`). -/
theorem J_sq_neg {R : Type} [CommRing R] (v : Pair R) :
    J (J v) = pairNeg v := by
  rcases v with ⟨a, b⟩; rfl

/-- Four perpendicular steps close the loop identically (`J⁴ = I`, `i⁴ = 1`). -/
theorem J_fourth_id {R : Type} [CommRing R] (v : Pair R) :
    J (J (J (J v))) = v := by
  rcases v with ⟨a, b⟩
  dsimp only [J]
  exact Prod.ext (r_neg_neg a) (r_neg_neg b)

/-- Distinguishing the three fundamental operations: perpendicularity, opposition, return. -/
theorem three_operations_profile {R : Type} [CommRing R] (v : Pair R) :
    pairDot v (J v) = 0 ∧
    pairDot v (pairNeg v) = - pairNormSq v ∧
    pairDot v v = pairNormSq v :=
  ⟨J_orthogonal v, by dsimp only [pairNormSq, pairDot, pairNeg]; ring0, rfl⟩

theorem perpendicular_distinct_from_return_and_opposite (v : Pair Int)
    (hne : v ≠ (0, 0)) :
    J v ≠ v ∧ J v ≠ pairNeg v := by
  rcases v with ⟨a, b⟩
  constructor
  · intro h
    have h1 : -b = a := congrArg Prod.fst h
    have h2 : a = b := congrArg Prod.snd h
    have ha2 : a + a = 0 := by
      rw [← h2] at h1
      have h0 : a + (-a) = 0 := r_add_neg_cancel a
      rw [h1] at h0
      exact h0
    have ha0 : a = 0 := int_add_self_eq_zero a ha2
    have hb0 : b = 0 := by rw [← h2, ha0]
    exact hne (Prod.ext ha0 hb0)
  · intro h
    have h1 : -b = -a := congrArg Prod.fst h
    have h2 : a = -b := congrArg Prod.snd h
    have ha2 : a + a = 0 := by
      have h0 : a + (-a) = 0 := r_add_neg_cancel a
      rw [← h1, ← h2] at h0
      exact h0
    have ha0 : a = 0 := int_add_self_eq_zero a ha2
    have hb0 : b = 0 := by
      have hnb : -b = 0 := by rw [← h2, ha0]
      have hneg := congrArg Neg.neg hnb
      rw [r_neg_neg, r_neg_zero] at hneg
      exact hneg
    exact hne (Prod.ext ha0 hb0)

/-- **Exact Measurement Frame Decomposition & Parseval Conservation:**
    Fixing ANY unit reference `e` (`‖e‖² = 1`), the quarter-turn `J e` forms an exact
    orthonormal measurement frame: every state `x` decomposes identically as
      `x = ⟨e, x⟩ • e + ⟨J e, x⟩ • (J e)`
    with exact length conservation `‖x‖² = ⟨e, x⟩² + ⟨J e, x⟩²`. -/
theorem measurement_frame_exact {R : Type} [CommRing R]
    (e x : Pair R) (he : pairNormSq e = 1) :
    pairDot e (J e) = 0 ∧
    pairNormSq (J e) = 1 ∧
    pairAdd (pairScale (pairDot e x) e) (pairScale (pairDot (J e) x) (J e)) = x ∧
    pairNormSq x = pairDot e x * pairDot e x + pairDot (J e) x * pairDot (J e) x := by
  rcases e with ⟨e0, e1⟩
  rcases x with ⟨x0, x1⟩
  dsimp only [pairNormSq, pairDot] at he
  refine ⟨J_orthogonal (e0, e1), ?_, ?_, ?_⟩
  · rw [J_preserves_norm]; exact he
  · dsimp only [J, pairDot, pairAdd, pairScale]
    apply Prod.ext
    · have h : (e0 * x0 + e1 * x1) * e0 + (-e1 * x0 + e0 * x1) * -e1 = (e0 * e0 + e1 * e1) * x0 := by ring0
      rw [h, he, Semiring.one_mul]
    · have h : (e0 * x0 + e1 * x1) * e1 + (-e1 * x0 + e0 * x1) * e0 = (e0 * e0 + e1 * e1) * x1 := by ring0
      rw [h, he, Semiring.one_mul]
  · dsimp only [J, pairDot, pairNormSq]
    have h : (e0 * x0 + e1 * x1) * (e0 * x0 + e1 * x1) +
        (-e1 * x0 + e0 * x1) * (-e1 * x0 + e0 * x1) =
        (e0 * e0 + e1 * e1) * (x0 * x0 + x1 * x1) := by ring0
    rw [h, he, Semiring.one_mul]

/-- **Linearization on the Closed Sphere (`‖e + ε v‖² - ‖e‖² = 2 ε ⟨e, v⟩ + ε² ‖v‖²`):**
    Expanding a displaced reference `e + ε v` separates first-order (linear) norm drift
    `2 ε ⟨e, v⟩` from second-order (curvature) drift `ε² ‖v‖²`. -/
theorem sphere_linearization_expansion {R : Type} [CommRing R]
    (e v : Pair R) (ε : R) :
    pairNormSq (pairAdd e (pairScale ε v)) - pairNormSq e =
      2 * ε * pairDot e v + ε * ε * pairNormSq v := by
  rcases e with ⟨e0, e1⟩
  rcases v with ⟨v0, v1⟩
  dsimp only [pairNormSq, pairDot, pairAdd, pairScale]
  ring0

/-- **Perpendicularity ⟺ First-Order Linearization on `S¹`:**
    Assuming `2`-cancellation (`x + x = 0 → x = 0`), a direction `v` preserves the norm
    of `e` to first order (`‖e + ε v‖² = ‖e‖² + ε² ‖v‖²` for all `ε`) **if and only if**
    `v` is perpendicular to `e` (`⟨e, v⟩ = 0`). -/
theorem sphere_linearization_iff_perpendicular {R : Type} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0)
    (e v : Pair R) :
    (∀ ε : R, pairNormSq (pairAdd e (pairScale ε v)) =
      pairNormSq e + ε * ε * pairNormSq v) ↔ pairDot e v = 0 := by
  constructor
  · intro h
    have h1 := h 1
    have hexp := sphere_linearization_expansion e v 1
    rw [h1] at hexp
    have h2dot : pairDot e v + pairDot e v = 0 := by
      have ha : pairDot e v + pairDot e v =
          (2 * (1 : R) * pairDot e v + 1 * 1 * pairNormSq v) -
          ((pairNormSq e + 1 * 1 * pairNormSq v) - pairNormSq e) := by ring0
      rw [ha, ← hexp]
      ring0
    exact h2 (pairDot e v) h2dot
  · intro hperp ε
    have hexp := sphere_linearization_expansion e v ε
    rw [hperp] at hexp
    have h1 : pairNormSq (pairAdd e (pairScale ε v)) =
        (pairNormSq (pairAdd e (pairScale ε v)) - pairNormSq e) + pairNormSq e := by ring0
    rw [h1, hexp]
    ring0

/-- **Tangent Space Uniqueness (`T_e S¹ = span(J e)`):**
    At any unit reference `e` (`‖e‖² = 1`), every perpendicular/tangent direction `v`
    (`⟨e, v⟩ = 0`) is uniquely a scalar multiple of the quarter-turn `J e`:
    `v = ⟨J e, v⟩ • (J e)`. Thus algebraic `J` *is* the linearization of the circle. -/
theorem tangent_uniquely_quarterTurn {R : Type} [CommRing R]
    (e v : Pair R) (he : pairNormSq e = 1) (hperp : pairDot e v = 0) :
    v = pairScale (pairDot (J e) v) (J e) := by
  have hframe := (measurement_frame_exact e v he).2.2.1
  rw [hperp] at hframe
  rcases e with ⟨e0, e1⟩
  rcases v with ⟨v0, v1⟩
  dsimp only [pairAdd, pairScale, J, pairDot] at hframe ⊢
  apply Prod.ext
  · rw [← congrArg Prod.fst hframe]; ring0
  · rw [← congrArg Prod.snd hframe]; ring0

/-- Canonical symplectic 2-form induced directly by the quarter-turn generator:
    `ω(u, v) = ⟨J u, v⟩` (the phase-space area form of Hamiltonian mechanics). -/
def sympForm {R : Type} [CommRing R] (u v : Pair R) : R :=
  pairDot (J u) v

/-- **Symplectic Geometry Directly From `J`:**
    `ω(u, v) = ⟨J u, v⟩` is alternating (`ω(u, u) = 0`), skew-symmetric (`ω(u, v) = -ω(v, u)`),
    bilinear, `J`-invariant (`ω(Ju, Jv) = ω(u, v)`), and non-degenerate (`ω((1,0), (0,1)) = 1`). -/
theorem symplectic_form_from_J {R : Type} [CommRing R] (r : R) (u v w : Pair R) :
    sympForm u u = 0 ∧
    sympForm u v = -sympForm v u ∧
    sympForm (J u) (J v) = sympForm u v ∧
    sympForm (pairScale r u) v = r * sympForm u v ∧
    sympForm (pairAdd u w) v = sympForm u v + sympForm w v ∧
    sympForm ((1 : R), 0) (0, 1) = 1 := by
  rcases u with ⟨u0, u1⟩
  rcases v with ⟨v0, v1⟩
  rcases w with ⟨w0, w1⟩
  dsimp only [sympForm, pairDot, pairScale, pairAdd, J]
  refine ⟨by ring0, by ring0, by ring0, by ring0, by ring0, by ring0⟩

/-! ## 3. Implicit Perpendicularity, Forced Complex Multiplication & Loop Counting -/

def countCoord {R : Type} (v : Pair R) : R := v.1

theorem orthogonal_motion_leaves_count_unchanged {R : Type} [CommRing R] (x y : R) :
    countCoord (pairAdd (x, 0) (0, y)) = countCoord (x, 0) := by
  dsimp only [countCoord, pairAdd]; ring0

theorem pythagorean_diagonal {R : Type} [CommRing R] (a b : R) :
    pairNormSq (a, b) = pairNormSq (a, 0) + pairNormSq (0, b) := by
  dsimp only [pairNormSq, pairDot]; ring0

/-- Standard complex multiplication on `Pair R`. -/
def complexMul {R : Type} [CommRing R] (u v : Pair R) : Pair R :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- **Uniqueness of the first algebra:** Any bilinear product on `Pair R` with
    unit `(1, 0)` and perpendicular generator `(0, 1)² = (-1, 0)` is uniquely
    forced to be complex multiplication. -/
theorem quarter_turn_forces_complex_mul {R : Type} [CommRing R]
    (mul : Pair R → Pair R → Pair R)
    (hBilin : ∀ a b c d : R,
      mul (a, b) (c, d) =
        pairAdd
          (pairAdd (pairScale (a * c) (mul (1, 0) (1, 0)))
                   (pairScale (a * d) (mul (1, 0) (0, 1))))
          (pairAdd (pairScale (b * c) (mul (0, 1) (1, 0)))
                   (pairScale (b * d) (mul (0, 1) (0, 1)))))
    (hOneL : ∀ v, mul (1, 0) v = v)
    (hOneR : ∀ v, mul v (1, 0) = v)
    (hISq : mul (0, 1) (0, 1) = (-1, 0))
    (u v : Pair R) :
    mul u v = complexMul u v := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  rw [hBilin a b c d, hOneL (1, 0), hOneL (0, 1), hOneR (0, 1), hISq]
  dsimp only [pairAdd, pairScale, complexMul]
  exact Prod.ext (by ring0) (by ring0)

/-- Complex multiplication preserves squared norm exactly (Brahmagupta–Fibonacci). -/
theorem brahmagupta_fibonacci {R : Type} [CommRing R] (u v : Pair R) :
    pairNormSq (complexMul u v) = pairNormSq u * pairNormSq v := by
  dsimp only [pairNormSq, pairDot, complexMul]; ring0

/-- Exact rational parametrization of the closed unit circle `S¹` without trigonometry. -/
theorem stereographic_unit_circle {R : Type} [CommRing R] (t : R) :
    pairNormSq (1 - t * t, 2 * t) = (1 + t * t) * (1 + t * t) := by
  dsimp only [pairNormSq, pairDot]; ring0

/-- `n`-fold iteration of a closed loop step. -/
def iterLoop {α : Type} : Nat → (α → α) → α → α
  | 0,     _, x => x
  | n + 1, f, x => f (iterLoop n f x)

/-- Addition is sequential concatenation of closed loops. -/
theorem iterLoop_add {α : Type} (m n : Nat) (f : α → α) (x : α) :
    iterLoop (m + n) f x = iterLoop m f (iterLoop n f x) := by
  induction m with
  | zero =>
      rw [Nat.zero_add]; rfl
  | succ k ih =>
      rw [Nat.succ_add, iterLoop, ih, iterLoop]

/-- Multiplication is nested loop scaling (`m` laps of an `n`-cycle). -/
theorem iterLoop_mul {α : Type} (m n : Nat) (f : α → α) (x : α) :
    iterLoop (m * n) f x = iterLoop m (iterLoop n f) x := by
  induction m with
  | zero =>
      rw [Nat.zero_mul]; rfl
  | succ k ih =>
      have h : (k + 1) * n = n + k * n := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [h, iterLoop_add, ih, iterLoop]

/-- Every natural number `n` is an exact completed return count of the quarter-turn loop (`J^{4n} = id`). -/
theorem quarterTurn_completed_laps {R : Type} [CommRing R] (n : Nat) (x : Pair R) :
    iterLoop (4 * n) (J (R := R)) x = x := by
  rw [Nat.mul_comm, iterLoop_mul]
  induction n with
  | zero => rfl
  | succ k ih =>
      change J (J (J (J (iterLoop k (iterLoop 4 (J (R := R))) x)))) = x
      rw [ih, J_fourth_id]

/-- **Bridge from Layer 1 (`RelationalLaws.iterateRef`):**
    The quarter-turn loop `iterLoop n J` is literally an instance of Law 2's
    relational state update `R_{t+1} = F(R_t, X_t)` applied `n` times. -/
theorem quarterTurn_eq_iterateRef {R : Type} [CommRing R] (n : Nat) (x : Pair R) :
    iterLoop n (J (R := R)) x =
      IdentityGenerator.RelationalLaws.iterateRef (fun r (_ : Unit) => J r) x (List.replicate n ()) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ]
      change iterLoop (k + 1) (J (R := R)) x =
        IdentityGenerator.RelationalLaws.iterateRef (fun r (_ : Unit) => J r) (J x) (List.replicate k ())
      rw [← ih (J x)]
      exact iterLoop_add k 1 (J (R := R)) x

/-! ## 4. Constructive Operational Universality of `J` (Executable Compilers) -/

/-- Encode a bit onto `C₄ ⊂ S¹`: `false ↦ (1, 0) = J⁰`, `true ↦ (0, 1) = J¹`. -/
def bitToJ (b : Bool) : Pair Int :=
  if b then (0, 1) else (1, 0)

theorem bitToJ_unit (b : Bool) : pairNormSq (bitToJ b) = 1 := by
  cases b <;> rfl

/-- Quarter-turn `AND`: compose `J^a · J^b` and check opposition (`Re < 0`). -/
def quarterTurnAnd (a b : Bool) : Bool :=
  decide ((complexMul (bitToJ a) (bitToJ b)).1 < 0)

/-- Quarter-turn `NAND`: compose `J^a · J^b` and check non-opposition (`0 ≤ Re`). -/
def quarterTurnNand (a b : Bool) : Bool :=
  decide (0 ≤ (complexMul (bitToJ a) (bitToJ b)).1)

theorem quarterTurn_implements_and (a b : Bool) :
    quarterTurnAnd a b = (a && b) := by
  cases a <;> cases b <;> rfl

theorem quarterTurn_implements_nand (a b : Bool) :
    quarterTurnNand a b = !(a && b) := by
  cases a <;> cases b <;> rfl

/-- Circuits constructed strictly from input reads, a zero reference, and
    the single quarter-turn opposition gate `quarterTurnNand`. -/
inductive JCircuit (n : Nat) : Type where
  | zero  : JCircuit n
  | var   : Fin n → JCircuit n
  | jNand : JCircuit n → JCircuit n → JCircuit n

def JCircuit.eval {n : Nat} : JCircuit n → (Fin n → Bool) → Bool
  | .zero,        _ => false
  | .var i,       x => x i
  | .jNand c₁ c₂, x => quarterTurnNand (c₁.eval x) (c₂.eval x)

def JCircuit.jNot {n : Nat} (c : JCircuit n) : JCircuit n := .jNand c c
def JCircuit.jAnd {n : Nat} (c₁ c₂ : JCircuit n) : JCircuit n := JCircuit.jNot (.jNand c₁ c₂)
def JCircuit.jOr  {n : Nat} (c₁ c₂ : JCircuit n) : JCircuit n := .jNand (JCircuit.jNot c₁) (JCircuit.jNot c₂)
def JCircuit.jMux {n : Nat} (sel cT cF : JCircuit n) : JCircuit n :=
  JCircuit.jOr (JCircuit.jAnd sel cT) (JCircuit.jAnd (JCircuit.jNot sel) cF)

theorem JCircuit.eval_jNot {n : Nat} (c : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jNot c).eval x = !(c.eval x) := by
  change quarterTurnNand (c.eval x) (c.eval x) = !(c.eval x)
  rw [quarterTurn_implements_nand]; cases c.eval x <;> rfl

theorem JCircuit.eval_jAnd {n : Nat} (c₁ c₂ : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jAnd c₁ c₂).eval x = (c₁.eval x && c₂.eval x) := by
  change (JCircuit.jNot (.jNand c₁ c₂)).eval x = _
  rw [eval_jNot]; dsimp only [eval]; rw [quarterTurn_implements_nand]
  cases c₁.eval x <;> cases c₂.eval x <;> rfl

theorem JCircuit.eval_jOr {n : Nat} (c₁ c₂ : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jOr c₁ c₂).eval x = (c₁.eval x || c₂.eval x) := by
  change quarterTurnNand ((JCircuit.jNot c₁).eval x) ((JCircuit.jNot c₂).eval x) = _
  rw [eval_jNot, eval_jNot, quarterTurn_implements_nand]
  cases c₁.eval x <;> cases c₂.eval x <;> rfl

theorem JCircuit.eval_jMux {n : Nat} (sel cT cF : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jMux sel cT cF).eval x = if sel.eval x then cT.eval x else cF.eval x := by
  dsimp only [jMux]
  rw [eval_jOr, eval_jAnd, eval_jAnd, eval_jNot]
  cases sel.eval x <;> cases cT.eval x <;> cases cF.eval x <;> rfl

def JCircuit.lift {n : Nat} : JCircuit n → JCircuit (n + 1)
  | .zero        => .zero
  | .var i       => .var ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  | .jNand c₁ c₂ => .jNand c₁.lift c₂.lift

def tailInput {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def consInput {n : Nat} (b : Bool) (xs : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else xs ⟨i.val - 1, by
    cases hk : i.val with
    | zero => exact False.elim (h hk)
    | succ m =>
        have hlt : m + 1 < n + 1 := by rw [← hk]; exact i.isLt
        exact Nat.lt_of_succ_lt_succ hlt⟩

theorem JCircuit.eval_lift {n : Nat} (c : JCircuit n) (x : Fin (n + 1) → Bool) :
    c.lift.eval x = c.eval (tailInput x) := by
  induction c with
  | zero => rfl
  | var i => rfl
  | jNand c₁ c₂ ih₁ ih₂ =>
      change quarterTurnNand (c₁.lift.eval x) (c₂.lift.eval x) =
        quarterTurnNand (c₁.eval (tailInput x)) (c₂.eval (tailInput x))
      rw [ih₁, ih₂]

theorem consInput_head_tail {n : Nat} (x : Fin (n + 1) → Bool) :
    consInput (x ⟨0, Nat.zero_lt_succ n⟩) (tailInput x) = x := by
  funext ⟨k, hk⟩
  dsimp only [consInput, tailInput]
  cases k with
  | zero =>
      rw [dite_pos0 rfl]
  | succ m =>
      have hne : m + 1 ≠ 0 := fun h => Nat.noConfusion h
      rw [dite_neg0 hne]
      rfl

/-- **Constructive Compiler `compileBool` (Executable):**
    Directly synthesizes a `JCircuit n` for ANY finite Boolean function `f : (Fin n → Bool) → Bool`. -/
def compileBool : (n : Nat) → ((Fin n → Bool) → Bool) → JCircuit n
  | 0, f => if f (fun i => Fin.elim0 i) then JCircuit.jNot .zero else .zero
  | n + 1, f =>
      let cT := compileBool n (fun xs => f (consInput true xs))
      let cF := compileBool n (fun xs => f (consInput false xs))
      JCircuit.jMux (.var ⟨0, Nat.zero_lt_succ n⟩) cT.lift cF.lift

theorem compileBool_correct :
    (n : Nat) → (f : (Fin n → Bool) → Bool) → (x : Fin n → Bool) →
      (compileBool n f).eval x = f x
  | 0, f, x => by
      have hx : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      subst hx
      dsimp only [compileBool]
      cases hf : f (fun i => Fin.elim0 i) with
      | false => rfl
      | true  =>
          rw [ite_pos0 rfl, JCircuit.eval_jNot]; rfl
  | n + 1, f, x => by
      dsimp only [compileBool]
      rw [JCircuit.eval_jMux, JCircuit.eval_lift, JCircuit.eval_lift,
          compileBool_correct, compileBool_correct]
      change (if x ⟨0, Nat.zero_lt_succ n⟩ = true then
        f (consInput true (tailInput x)) else f (consInput false (tailInput x))) = f x
      have h := consInput_head_tail x
      cases hx0 : x ⟨0, Nat.zero_lt_succ n⟩ with
      | true =>
          rw [hx0] at h
          change f (consInput true (tailInput x)) = f x
          rw [h]
      | false =>
          rw [hx0] at h
          change f (consInput false (tailInput x)) = f x
          rw [h]

/-- **Constructive Multi-Output Compiler (Executable):**
    Compiles ANY multi-bit function `F : (Fin n → Bool) → (Fin m → Bool)` into `J`-circuits. -/
def compileMulti (n m : Nat) (F : (Fin n → Bool) → (Fin m → Bool)) : Fin m → JCircuit n :=
  fun j => compileBool n (fun x => F x j)

theorem compileMulti_correct (n m : Nat) (F : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) (j : Fin m) :
    (compileMulti n m F j).eval x = F x j :=
  compileBool_correct n (fun y => F y j) x

/-- **Constructive Turing Machine Step Compiler (Executable):**
    Compiles ANY finite-state / Turing machine transition table
    `(state, symbol) ↦ (next_state, written_symbol, head_move)` directly into pure `J`-circuits. -/
def compileTuringStep (sBits symBits : Nat)
    (delta : (Fin sBits → Bool) → (Fin symBits → Bool) →
             (Fin sBits → Bool) × (Fin symBits → Bool) × Bool) :
    (Fin sBits → JCircuit (sBits + symBits)) ×
    (Fin symBits → JCircuit (sBits + symBits)) ×
    JCircuit (sBits + symBits) :=
  let splitIn (x : Fin (sBits + symBits) → Bool) :
      (Fin sBits → Bool) × (Fin symBits → Bool) :=
    (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right sBits symBits)⟩,
     fun j => x ⟨sBits + j.val, Nat.add_lt_add_left j.isLt sBits⟩)
  (compileMulti (sBits + symBits) sBits   (fun x => (delta (splitIn x).1 (splitIn x).2).1),
   compileMulti (sBits + symBits) symBits (fun x => (delta (splitIn x).1 (splitIn x).2).2.1),
   compileBool  (sBits + symBits)         (fun x => (delta (splitIn x).1 (splitIn x).2).2.2))

theorem compileTuringStep_correct (sBits symBits : Nat)
    (delta : (Fin sBits → Bool) → (Fin symBits → Bool) →
             (Fin sBits → Bool) × (Fin symBits → Bool) × Bool)
    (x : Fin (sBits + symBits) → Bool) :
    let splitIn : (Fin sBits → Bool) × (Fin symBits → Bool) :=
      (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right sBits symBits)⟩,
       fun j => x ⟨sBits + j.val, Nat.add_lt_add_left j.isLt sBits⟩)
    let compiled := compileTuringStep sBits symBits delta
    let (st', sy', mv) := delta splitIn.1 splitIn.2
    (∀ i : Fin sBits,   (compiled.1 i).eval x = st' i) ∧
    (∀ j : Fin symBits, (compiled.2.1 j).eval x = sy' j) ∧
    compiled.2.2.eval x = mv :=
  ⟨fun i => compileMulti_correct _ _ _ x i,
   fun j => compileMulti_correct _ _ _ x j,
   compileBool_correct _ _ x⟩

end IdentityGenerator.QuarterTurn
