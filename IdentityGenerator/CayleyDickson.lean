import IdentityGenerator.IntegerLaws
import IdentityGenerator.QuarterTurn
import IdentityGenerator.ConstructiveRing

/-!
# Layer 3 — Recovering Interaction Order (`4D`) & Context (`8D`) Up to the Hurwitz Ceiling

Layer 2 (`S¹`, `2D`) only recovers identity for **one isolated distinction** — because it
is commutative (`ab = ba`), it erases who acted on whom inside an interaction net.
Asking *"what is the minimum needed to recover identity for ordered interactions (`ab ≠ ba`),
and then for grouped contexts (`(ab)c ≠ a(bc)`), while keeping lengths intact?"* unfolds
the 3-line inductive doubling generator `CD R : Nat → Type` directly from `QuarterTurn`
(`cd1_eq_quarterTurn`):
- `CD R 0 = R` (Reals,       dim 1,  `S⁰`)
- `CD R 1 = C` (Complex,     dim 2,  `S¹` — one closed distinction)
- `CD R 2 = H` (Quaternions, dim 4,  `S³` — ordered interactions, associative)
- `CD R 3 = O` (Octonions,   dim 8,  `S⁷` — grouped contexts, single-reference ceiling)
- `CD R 4 = S` (Sedenions,   dim 16, `S¹⁵` — single reference hits blind spots)
- `CD R 5 = P` (Pathions,    dim 32, `S³¹` — composite multi-reference nets) ...

Every universal identity (conjugate involution, anti-automorphism `conj(xy) = conj(y) conj(x)`,
parallelogram law, subalgebra embedding) is proved by induction for ALL `n : Nat`.
Then we prove the exact sharp Hurwitz dichotomies over `Int` (`n ≤ 3` single-reference
ceiling), Moufang identities at `8D`, and qualitative closure at `16D`.
-/

namespace IdentityGenerator.CayleyDickson

attribute [local instance 2000] IdentityGenerator.IntegerLaws.ring

open Lean.Grind IdentityGenerator.ConstructiveRing

/-! ## 1. The 3-Line Inductive Generator -/

/-- The entire Cayley–Dickson tower generated inductively from a base ring `R`. -/
abbrev CD (R : Type) : Nat → Type
  | 0     => R
  | n + 1 => CD R n × CD R n

/-- Algebraic dimension at level `n`: `1, 2, 4, 8, 16, 32, ...`. -/
def cdDim : Nat → Nat
  | 0     => 1
  | n + 1 => 2 * cdDim n

theorem cdDim_eq_pow (n : Nat) : cdDim n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change 2 * cdDim k = 2 ^ k * 2
      rw [ih, Nat.mul_comm]

/-! ## 2. Universal Recursive Operations for All `n : Nat` -/

def cdZero {R : Type} [CommRing R] : {n : Nat} → CD R n
  | 0     => 0
  | _ + 1 => (cdZero, cdZero)

def cdOne {R : Type} [CommRing R] : {n : Nat} → CD R n
  | 0     => 1
  | _ + 1 => (cdOne, cdZero)

def cdNeg {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n
  | 0,     x      => -x
  | _ + 1, (a, b) => (cdNeg a, cdNeg b)

def cdAdd {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => x + y
  | _ + 1, (a, b), (c, d) => (cdAdd a c, cdAdd b d)

def cdSub {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => x - y
  | _ + 1, (a, b), (c, d) => (cdSub a c, cdSub b d)

def cdScale {R : Type} [CommRing R] (s : R) : {n : Nat} → CD R n → CD R n
  | 0,     x      => s * x
  | _ + 1, (a, b) => (cdScale s a, cdScale s b)

def cdConj {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n
  | 0,     x      => x
  | _ + 1, (a, b) => (cdConj a, cdNeg b)

/-- Standard Cayley–Dickson multiplication (Schafer / Baez / Biss–Dugger–Isaksen):
    `(a, b) * (c, d) = (ac - d̄ b,  da + b c̄)`. -/
def cdMul {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => x * y
  | _ + 1, (a, b), (c, d) =>
      (cdSub (cdMul a c) (cdMul (cdConj d) b),
       cdAdd (cdMul d a) (cdMul b (cdConj c)))

def cdDot {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → R
  | 0,     x,      y      => x * y
  | _ + 1, (a, b), (c, d) => cdDot a c + cdDot b d

def cdNormSq {R : Type} [CommRing R] : {n : Nat} → CD R n → R
  | 0,     x      => x * x
  | _ + 1, (a, b) => cdNormSq a + cdNormSq b

def cdRe {R : Type} [CommRing R] : {n : Nat} → CD R n → R
  | 0,     x      => x
  | _ + 1, (a, _) => cdRe a

/-- Canonical subalgebra embedding `CD R n ↪ CD R (n + 1)` via `x ↦ (x, 0)`. -/
def cdEmbed {R : Type} [CommRing R] {n : Nat} (x : CD R n) : CD R (n + 1) :=
  (x, cdZero)

/-- Iterated subalgebra embedding `CD R n ↪ CD R (n + k)`. -/
def cdEmbedUp {R : Type} [CommRing R] {n : Nat} : (k : Nat) → CD R n → CD R (n + k)
  | 0,     x => x
  | k + 1, x => cdEmbed (cdEmbedUp k x)

/-- Purely imaginary predicate: `conj(x) = -x`. -/
def cdIsImag {R : Type} [CommRing R] {n : Nat} (x : CD R n) : Prop :=
  cdConj x = cdNeg x

/-! ## 3. Universal Identities Proved by Induction for All `n : Nat` -/

theorem cdAdd_comm {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdAdd x y = cdAdd y x
  | 0, x, y => by dsimp only [cdAdd]; ring0
  | _ + 1, (a, b), (c, d) => Prod.ext (cdAdd_comm a c) (cdAdd_comm b d)

theorem cdAdd_assoc {R : Type} [CommRing R] : {n : Nat} → (x y z : CD R n) →
    cdAdd (cdAdd x y) z = cdAdd x (cdAdd y z)
  | 0, x, y, z => by dsimp only [cdAdd]; ring0
  | _ + 1, (a, b), (c, d), (e, f) => Prod.ext (cdAdd_assoc a c e) (cdAdd_assoc b d f)

theorem cdAdd_zero_left {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdAdd cdZero x = x
  | 0, x => by dsimp only [cdAdd, cdZero]; ring0
  | _ + 1, (a, b) => Prod.ext (cdAdd_zero_left a) (cdAdd_zero_left b)

theorem cdAdd_zero_right {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdAdd x cdZero = x
  | 0, x => by dsimp only [cdAdd, cdZero]; ring0
  | _ + 1, (a, b) => Prod.ext (cdAdd_zero_right a) (cdAdd_zero_right b)

theorem cdNeg_zero {R : Type} [CommRing R] : {n : Nat} →
    cdNeg (cdZero : CD R n) = cdZero
  | 0 => by dsimp only [cdNeg, cdZero]; ring0
  | _ + 1 => Prod.ext cdNeg_zero cdNeg_zero

theorem cdNeg_neg {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdNeg (cdNeg x) = x
  | 0, x => by dsimp only [cdNeg]; ring0
  | _ + 1, (a, b) => Prod.ext (cdNeg_neg a) (cdNeg_neg b)

theorem cdNeg_add {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNeg (cdAdd x y) = cdAdd (cdNeg x) (cdNeg y)
  | 0, x, y => by dsimp only [cdNeg, cdAdd]; ring0
  | _ + 1, (a, b), (c, d) => Prod.ext (cdNeg_add a c) (cdNeg_add b d)

theorem cdSub_eq_add_neg {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdSub x y = cdAdd x (cdNeg y)
  | 0, x, y => by dsimp only [cdSub, cdAdd, cdNeg]; ring0
  | _ + 1, (a, b), (c, d) => Prod.ext (cdSub_eq_add_neg a c) (cdSub_eq_add_neg b d)

theorem cdSub_zero_right {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdSub x cdZero = x
  | 0, x => by dsimp only [cdSub, cdZero]; ring0
  | _ + 1, (a, b) => Prod.ext (cdSub_zero_right a) (cdSub_zero_right b)

theorem cdSub_self {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdSub x x = cdZero
  | 0, x => by dsimp only [cdSub, cdZero]; ring0
  | _ + 1, (a, b) => Prod.ext (cdSub_self a) (cdSub_self b)

theorem cdAdd_neg_cancel {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdAdd x (cdNeg x) = cdZero
  | 0, x => by dsimp only [cdAdd, cdNeg, cdZero]; ring0
  | _ + 1, (a, b) => Prod.ext (cdAdd_neg_cancel a) (cdAdd_neg_cancel b)

theorem cdNeg_sub {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNeg (cdSub x y) = cdSub y x
  | 0, x, y => by dsimp only [cdNeg, cdSub]; ring0
  | _ + 1, (a, b), (c, d) => Prod.ext (cdNeg_sub a c) (cdNeg_sub b d)

theorem cdScale_add_left {R : Type} [CommRing R] (r s : R) : {n : Nat} → (x : CD R n) →
    cdScale (r + s) x = cdAdd (cdScale r x) (cdScale s x)
  | 0, x => by dsimp only [cdScale, cdAdd]; ring0
  | _ + 1, (a, b) => Prod.ext (cdScale_add_left r s a) (cdScale_add_left r s b)

theorem cdScale_add_right {R : Type} [CommRing R] (s : R) : {n : Nat} → (x y : CD R n) →
    cdScale s (cdAdd x y) = cdAdd (cdScale s x) (cdScale s y)
  | 0, x, y => by dsimp only [cdScale, cdAdd]; ring0
  | _ + 1, (a, b), (c, d) => Prod.ext (cdScale_add_right s a c) (cdScale_add_right s b d)

theorem cdScale_mul {R : Type} [CommRing R] (r s : R) : {n : Nat} → (x : CD R n) →
    cdScale (r * s) x = cdScale r (cdScale s x)
  | 0, x => by dsimp only [cdScale]; ring0
  | _ + 1, (a, b) => Prod.ext (cdScale_mul r s a) (cdScale_mul r s b)

theorem cdScale_one {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdScale (1 : R) x = x
  | 0, x => by dsimp only [cdScale]; ring0
  | _ + 1, (a, b) => Prod.ext (cdScale_one a) (cdScale_one b)

theorem cdScale_zero {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdScale (0 : R) x = cdZero
  | 0, x => by dsimp only [cdScale, cdZero]; ring0
  | _ + 1, (a, b) => Prod.ext (cdScale_zero a) (cdScale_zero b)

theorem cdScale_two {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdScale (2 : R) x = cdAdd x x
  | 0, x => by dsimp only [cdScale, cdAdd]; ring0
  | _ + 1, (a, b) => Prod.ext (cdScale_two a) (cdScale_two b)

theorem cdConj_zero {R : Type} [CommRing R] : {n : Nat} →
    cdConj (cdZero : CD R n) = cdZero
  | 0 => rfl
  | _ + 1 => Prod.ext cdConj_zero cdNeg_zero

theorem cdConj_one {R : Type} [CommRing R] : {n : Nat} →
    cdConj (cdOne : CD R n) = cdOne
  | 0 => rfl
  | _ + 1 => Prod.ext cdConj_one cdNeg_zero

theorem cdConj_neg {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdConj (cdNeg x) = cdNeg (cdConj x)
  | 0, _ => rfl
  | _ + 1, (a, _) => Prod.ext (cdConj_neg a) rfl

theorem cdConj_add {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdConj (cdAdd x y) = cdAdd (cdConj x) (cdConj y)
  | 0, _, _ => rfl
  | _ + 1, (a, b), (c, d) => Prod.ext (cdConj_add a c) (cdNeg_add b d)

theorem cdConj_sub {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdConj (cdSub x y) = cdSub (cdConj x) (cdConj y)
  | 0, _, _ => rfl
  | _ + 1, (_, _), (_, _) => by
      rw [cdSub_eq_add_neg, cdConj_add, cdConj_neg, cdSub_eq_add_neg]

theorem cdConj_involutive {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdConj (cdConj x) = x
  | 0, _ => rfl
  | _ + 1, (a, b) => Prod.ext (cdConj_involutive a) (cdNeg_neg b)

theorem cdMul_zero_both {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdMul cdZero x = cdZero ∧ cdMul x cdZero = cdZero
  | 0, x => ⟨by dsimp only [cdMul, cdZero]; ring0, by dsimp only [cdMul, cdZero]; ring0⟩
  | _ + 1, (a, b) => by
      have ha := cdMul_zero_both a
      have hb := cdMul_zero_both b
      have hcb := cdMul_zero_both (cdConj b)
      have hca := cdMul_zero_both (cdConj a)
      constructor
      · dsimp only [cdMul, cdZero]
        apply Prod.ext
        · rw [ha.1, hcb.2, cdSub_self]
        · rw [hb.2, hca.1, cdAdd_zero_left]
      · dsimp only [cdMul, cdZero]
        apply Prod.ext
        · rw [ha.2, cdConj_zero, hb.1, cdSub_self]
        · rw [ha.1, cdConj_zero, hb.2, cdAdd_zero_left]

theorem cdMul_zero_left {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul cdZero x = cdZero := (cdMul_zero_both x).1

theorem cdMul_zero_right {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul x cdZero = cdZero := (cdMul_zero_both x).2

theorem cdMul_one_both {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdMul cdOne x = x ∧ cdMul x cdOne = x
  | 0, x => ⟨by dsimp only [cdMul, cdOne]; ring0, by dsimp only [cdMul, cdOne]; ring0⟩
  | _ + 1, (a, b) => by
      have ha := cdMul_one_both a
      have hb := cdMul_one_both b
      constructor
      · dsimp only [cdMul, cdOne]
        apply Prod.ext
        · rw [ha.1, cdMul_zero_right, cdSub_zero_right]
        · rw [hb.2, cdMul_zero_left, cdAdd_zero_right]
      · dsimp only [cdMul, cdOne]
        apply Prod.ext
        · rw [ha.2, cdConj_zero, cdMul_zero_left, cdSub_zero_right]
        · rw [cdMul_zero_left, cdConj_one, hb.2, cdAdd_zero_left]

theorem cdMul_one_left {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul cdOne x = x := (cdMul_one_both x).1

theorem cdMul_one_right {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul x cdOne = x := (cdMul_one_both x).2

theorem cdMul_neg_both {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdMul (cdNeg x) y = cdNeg (cdMul x y) ∧ cdMul x (cdNeg y) = cdNeg (cdMul x y)
  | 0, x, y => ⟨by dsimp only [cdMul, cdNeg]; ring0, by dsimp only [cdMul, cdNeg]; ring0⟩
  | _ + 1, (a, b), (c, d) => by
      have hac := cdMul_neg_both a c
      have hdb := cdMul_neg_both (cdConj d) b
      have hda := cdMul_neg_both d a
      have hbc := cdMul_neg_both b (cdConj c)
      constructor
      · dsimp only [cdMul, cdNeg]
        apply Prod.ext
        · rw [hac.1, hdb.2, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add]
        · rw [hda.2, hbc.1, cdNeg_add]
      · dsimp only [cdMul, cdNeg]
        apply Prod.ext <;> dsimp only
        · rw [hac.2, cdConj_neg, hdb.1, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add]
        · rw [hda.1, cdConj_neg, hbc.2, cdNeg_add]

theorem cdMul_neg_left {R : Type} [CommRing R] {n : Nat} (x y : CD R n) :
    cdMul (cdNeg x) y = cdNeg (cdMul x y) := (cdMul_neg_both x y).1

theorem cdMul_neg_right {R : Type} [CommRing R] {n : Nat} (x y : CD R n) :
    cdMul x (cdNeg y) = cdNeg (cdMul x y) := (cdMul_neg_both x y).2

theorem cdAdd_four_swap {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdAdd (cdAdd a b) (cdAdd c d) = cdAdd (cdAdd a c) (cdAdd b d) := by
  rw [cdAdd_assoc, ← cdAdd_assoc b c d, cdAdd_comm b c, cdAdd_assoc c b d, ← cdAdd_assoc]

theorem cdMul_add_both {R : Type} [CommRing R] : {n : Nat} →
    (∀ x y z : CD R n, cdMul (cdAdd x y) z = cdAdd (cdMul x z) (cdMul y z)) ∧
    (∀ x y z : CD R n, cdMul x (cdAdd y z) = cdAdd (cdMul x y) (cdMul x z))
  | 0 => ⟨fun x y z => by dsimp only [cdMul, cdAdd]; ring0,
          fun x y z => by dsimp only [cdMul, cdAdd]; ring0⟩
  | m + 1 => by
      have ih := cdMul_add_both (R := R) (n := m)
      have ihL := ih.1
      have ihR := ih.2
      constructor
      · intro (a1, b1) (a2, b2) (c, d)
        dsimp only [cdMul, cdAdd]
        apply Prod.ext <;> dsimp only
        · rw [ihL, ihR, cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add]
          exact cdAdd_four_swap _ _ _ _
        · rw [ihR, ihL]
          exact cdAdd_four_swap _ _ _ _
      · intro (a, b) (c1, d1) (c2, d2)
        dsimp only [cdMul, cdAdd]
        apply Prod.ext <;> dsimp only
        · rw [cdConj_add, ihR, ihL, cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add]
          exact cdAdd_four_swap _ _ _ _
        · rw [cdConj_add, ihL, ihR]
          exact cdAdd_four_swap _ _ _ _

theorem cdMul_add_left {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul (cdAdd x y) z = cdAdd (cdMul x z) (cdMul y z) := cdMul_add_both.1 x y z

theorem cdMul_add_right {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul x (cdAdd y z) = cdAdd (cdMul x y) (cdMul x z) := cdMul_add_both.2 x y z

theorem cdScale_neg {R : Type} [CommRing R] (s : R) : {n : Nat} → (x : CD R n) →
    cdScale s (cdNeg x) = cdNeg (cdScale s x)
  | 0, x => by dsimp only [cdScale, cdNeg]; ring0
  | _ + 1, (a, b) => Prod.ext (cdScale_neg s a) (cdScale_neg s b)

theorem cdConj_scale {R : Type} [CommRing R] (s : R) : {n : Nat} → (x : CD R n) →
    cdConj (cdScale s x) = cdScale s (cdConj x)
  | 0, _ => rfl
  | _ + 1, (a, b) => Prod.ext (cdConj_scale s a) (cdScale_neg s b).symm

theorem cdMul_scale_both {R : Type} [CommRing R] (s : R) : {n : Nat} → (x y : CD R n) →
    cdMul (cdScale s x) y = cdScale s (cdMul x y) ∧
    cdMul x (cdScale s y) = cdScale s (cdMul x y)
  | 0, x, y => ⟨by dsimp only [cdMul, cdScale]; ring0, by dsimp only [cdMul, cdScale]; ring0⟩
  | _ + 1, (a, b), (c, d) => by
      have hac := cdMul_scale_both s a c
      have hdb := cdMul_scale_both s (cdConj d) b
      have hda := cdMul_scale_both s d a
      have hbc := cdMul_scale_both s b (cdConj c)
      constructor
      · dsimp only [cdMul, cdScale]
        apply Prod.ext
        · rw [hac.1, hdb.2, cdSub_eq_add_neg, cdSub_eq_add_neg, cdScale_add_right, cdScale_neg]
        · rw [hda.2, hbc.1, cdScale_add_right]
      · dsimp only [cdMul, cdScale]
        apply Prod.ext <;> dsimp only
        · rw [hac.2, cdConj_scale, hdb.1, cdSub_eq_add_neg, cdSub_eq_add_neg,
              cdScale_add_right, cdScale_neg]
        · rw [hda.1, cdConj_scale, hbc.2, cdScale_add_right]

theorem cdMul_scale_left {R : Type} [CommRing R] {n : Nat} (s : R) (x y : CD R n) :
    cdMul (cdScale s x) y = cdScale s (cdMul x y) := (cdMul_scale_both s x y).1

theorem cdMul_scale_right {R : Type} [CommRing R] {n : Nat} (s : R) (x y : CD R n) :
    cdMul x (cdScale s y) = cdScale s (cdMul x y) := (cdMul_scale_both s x y).2

theorem cdMul_sub_left {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul (cdSub x y) z = cdSub (cdMul x z) (cdMul y z) := by
  rw [cdSub_eq_add_neg, cdMul_add_left, cdMul_neg_left, ← cdSub_eq_add_neg]

theorem cdMul_sub_right {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul x (cdSub y z) = cdSub (cdMul x y) (cdMul x z) := by
  rw [cdSub_eq_add_neg, cdMul_add_right, cdMul_neg_right, ← cdSub_eq_add_neg]

/-- Conjugation is an exact anti-automorphism `conj(xy) = conj(y) conj(x)`
    at EVERY level `n : Nat` of the Cayley–Dickson tower. -/
theorem cdConj_mul {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdConj (cdMul x y) = cdMul (cdConj y) (cdConj x)
  | 0, x, y => by dsimp only [cdConj, cdMul]; ring0
  | _ + 1, (a, b), (c, d) => by
      have ih1 := cdConj_mul a c
      have ih2 := cdConj_mul (cdConj d) b
      dsimp only [cdConj, cdMul]
      apply Prod.ext
      · rw [cdConj_sub, ih1, ih2, cdConj_involutive, cdConj_neg,
            cdMul_neg_left, cdMul_neg_right, cdSub_eq_add_neg, cdSub_eq_add_neg,
            cdNeg_neg]
      · rw [cdNeg_add, cdMul_neg_left, cdMul_neg_left, cdConj_involutive, cdAdd_comm]

theorem cdNormSq_zero {R : Type} [CommRing R] : {n : Nat} →
    cdNormSq (cdZero : CD R n) = 0
  | 0 => by dsimp only [cdNormSq, cdZero]; ring0
  | _ + 1 => by dsimp only [cdNormSq, cdZero]; rw [cdNormSq_zero]; ring0

theorem cdNormSq_one {R : Type} [CommRing R] : {n : Nat} →
    cdNormSq (cdOne : CD R n) = 1
  | 0 => by dsimp only [cdNormSq, cdOne]; ring0
  | _ + 1 => by dsimp only [cdNormSq, cdOne]; rw [cdNormSq_one, cdNormSq_zero]; ring0

theorem cdNormSq_neg {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdNormSq (cdNeg x) = cdNormSq x
  | 0, x => by dsimp only [cdNormSq, cdNeg]; ring0
  | _ + 1, (a, b) => by dsimp only [cdNormSq, cdNeg]; rw [cdNormSq_neg a, cdNormSq_neg b]

theorem cdNormSq_conj {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdNormSq (cdConj x) = cdNormSq x
  | 0, _ => rfl
  | _ + 1, (a, b) => by
      dsimp only [cdNormSq, cdConj]; rw [cdNormSq_conj a, cdNormSq_neg b]

theorem cdNormSq_scale {R : Type} [CommRing R] (s : R) : {n : Nat} → (x : CD R n) →
    cdNormSq (cdScale s x) = (s * s) * cdNormSq x
  | 0, x => by dsimp only [cdNormSq, cdScale]; ring0
  | _ + 1, (a, b) => by
      dsimp only [cdNormSq, cdScale]; rw [cdNormSq_scale s a, cdNormSq_scale s b]; ring0

/-- Universal `S¹` loop closure (`x · x̄ = x̄ · x = ‖x‖² · 1`) across EVERY level `n : Nat`
    of the Cayley–Dickson tower. Every nonzero element in every `CD_n` (`1D, 2D, 4D, 8D, 16D, 32D, ...`)
    retains an exact two-sided inverse `x̄ / ‖x‖²` — separating `CD_n` from higher Clifford algebras
    `Cl(0, n ≥ 3)` and matrix algebras `M_k(ℝ)` (`k ≥ 2`), where nonzero elements lose invertibility. -/
theorem cd_mul_conj_self {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdMul x (cdConj x) = cdScale (cdNormSq x) cdOne ∧
    cdMul (cdConj x) x = cdScale (cdNormSq x) cdOne
  | 0, x => ⟨by dsimp only [cdMul, cdConj, cdScale, cdNormSq, cdOne]; ring0,
             by dsimp only [cdMul, cdConj, cdScale, cdNormSq, cdOne]; ring0⟩
  | _ + 1, (a, b) => by
      have ha := cd_mul_conj_self a
      have hb := cd_mul_conj_self b
      have hsz : ∀ {m : Nat} (s : R), cdScale s (cdZero : CD R m) = cdZero := by
        intro m s
        induction m with
        | zero => dsimp only [cdScale, cdZero]; ring0
        | succ m ih => exact Prod.ext ih ih
      constructor
      · dsimp only [cdMul, cdConj, cdScale, cdNormSq, cdOne]
        apply Prod.ext
        · rw [ha.1, cdConj_neg, cdMul_neg_left, cdSub_eq_add_neg, cdNeg_neg, hb.2,
              ← cdScale_add_left]
        · rw [cdMul_neg_left, cdConj_involutive, cdAdd_comm, cdAdd_neg_cancel, hsz]
      · dsimp only [cdMul, cdConj, cdScale, cdNormSq, cdOne]
        apply Prod.ext
        · rw [ha.2, cdMul_neg_right, cdSub_eq_add_neg, cdNeg_neg, hb.2, ← cdScale_add_left]
        · rw [cdMul_neg_left, cdAdd_neg_cancel, hsz]

theorem cdDot_comm {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdDot x y = cdDot y x
  | 0, x, y => by dsimp only [cdDot]; ring0
  | _ + 1, (a, b), (c, d) => by
      dsimp only [cdDot]; rw [cdDot_comm a c, cdDot_comm b d]

theorem cdDot_self {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdDot x x = cdNormSq x
  | 0, _ => rfl
  | _ + 1, (a, b) => by dsimp only [cdDot, cdNormSq]; rw [cdDot_self a, cdDot_self b]

/-- Universal parallelogram law across EVERY level `n : Nat` of the tower:
    `‖x + y‖² + ‖x - y‖² = 2‖x‖² + 2‖y‖²`.
    This is the algebraic engine behind exact multi-observer complementarity. -/
theorem cd_parallelogram {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNormSq (cdAdd x y) + cdNormSq (cdSub x y) =
      2 * cdNormSq x + 2 * cdNormSq y
  | 0, x, y => by dsimp only [cdNormSq, cdAdd, cdSub]; ring0
  | _ + 1, (a, b), (c, d) => by
      dsimp only [cdNormSq, cdAdd, cdSub]
      have h1 := cd_parallelogram a c
      have h2 := cd_parallelogram b d
      have hrearr :
          (cdNormSq (cdAdd a c) + cdNormSq (cdAdd b d)) +
          (cdNormSq (cdSub a c) + cdNormSq (cdSub b d)) =
          (cdNormSq (cdAdd a c) + cdNormSq (cdSub a c)) +
          (cdNormSq (cdAdd b d) + cdNormSq (cdSub b d)) := by ring0
      rw [hrearr, h1, h2]; ring0

/-! ## 4. Subalgebra Embeddings Preserve All Structure -/

theorem cdEmbed_zero {R : Type} [CommRing R] {n : Nat} :
    cdEmbed (cdZero : CD R n) = cdZero := rfl

theorem cdEmbed_mul {R : Type} [CommRing R] {n : Nat} (x y : CD R n) :
    cdEmbed (cdMul x y) = cdMul (cdEmbed x) (cdEmbed y) := by
  dsimp only [cdEmbed, cdMul]
  apply Prod.ext
  · rw [cdConj_zero, cdMul_zero_left, cdSub_zero_right]
  · rw [cdMul_zero_left, cdMul_zero_left, cdAdd_zero_left]

theorem cdEmbed_normSq {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdNormSq (cdEmbed x) = cdNormSq x := by
  dsimp only [cdEmbed, cdNormSq]
  rw [cdNormSq_zero]; ring0

theorem cdEmbed_injective {R : Type} [CommRing R] {n : Nat} {x y : CD R n}
    (h : cdEmbed x = cdEmbed y) : x = y := by
  exact (Prod.mk.inj h).1

theorem cdEmbedUp_zero {R : Type} [CommRing R] {n : Nat} : (k : Nat) →
    cdEmbedUp k (cdZero : CD R n) = cdZero
  | 0 => rfl
  | k + 1 => by
      change cdEmbed (cdEmbedUp k (cdZero : CD R n)) = cdZero
      rw [cdEmbedUp_zero k]; rfl

theorem cdEmbedUp_mul {R : Type} [CommRing R] {n : Nat} : (k : Nat) → (x y : CD R n) →
    cdEmbedUp k (cdMul x y) = cdMul (cdEmbedUp k x) (cdEmbedUp k y)
  | 0, _, _ => rfl
  | k + 1, x, y => by
      change cdEmbed (cdEmbedUp k (cdMul x y)) = cdMul (cdEmbed (cdEmbedUp k x)) (cdEmbed (cdEmbedUp k y))
      rw [cdEmbedUp_mul k x y, cdEmbed_mul]

theorem cdEmbedUp_normSq {R : Type} [CommRing R] {n : Nat} : (k : Nat) → (x : CD R n) →
    cdNormSq (cdEmbedUp k x) = cdNormSq x
  | 0, _ => rfl
  | k + 1, x => by
      change cdNormSq (cdEmbed (cdEmbedUp k x)) = cdNormSq x
      rw [cdEmbed_normSq, cdEmbedUp_normSq k x]

theorem cdEmbedUp_injective {R : Type} [CommRing R] {n : Nat} : (k : Nat) →
    {x y : CD R n} → cdEmbedUp k x = cdEmbedUp k y → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => cdEmbedUp_injective k (cdEmbed_injective h)

/-- New perpendicular unit `ℓ = (0, 1)` adjoined at level `n + 1`. -/
def cdPerp {R : Type} [CommRing R] {n : Nat} : CD R (n + 1) :=
  (cdZero, cdOne)

/-- Universal triadic axis doubling across EVERY level `n : Nat` of the tower:
    adjoining a single new perpendicular unit `ℓ = (0, 1)` to any purely imaginary
    element `x` (`cdIsImag x`, `cdRe x = 0`) forces their interaction `k = x' · ℓ`
    to equal `(0, x)`, anti-commute (`ℓ · x' = -k`), form a mutually perpendicular
    triad orthogonal to the scalar axis `1` (`x' ⊥ ℓ`, `x' ⊥ k`, `ℓ ⊥ k`, `1 ⊥ k`),
    preserve norm (`‖k‖² = ‖x‖²`), and remain purely imaginary for the next rung. -/
theorem cd_triad_doubling {R : Type} [CommRing R] {n : Nat} (x : CD R n)
    (himag : cdIsImag x) (hre : cdRe x = 0) :
    let x' : CD R (n + 1) := cdEmbed x
    let l  : CD R (n + 1) := cdPerp
    let k  : CD R (n + 1) := cdMul x' l
    k = (cdZero, x) ∧
    cdMul l x' = cdNeg k ∧
    cdDot x' l = 0 ∧
    cdDot x' k = 0 ∧
    cdDot l k = 0 ∧
    cdDot cdOne k = 0 ∧
    cdNormSq k = cdNormSq x ∧
    cdIsImag k ∧
    cdRe k = 0 := by
  have hdot0 : ∀ {m : Nat} (y : CD R m), cdDot y cdZero = 0 := by
    intro m
    induction m with
    | zero => intro y; dsimp only [cdDot, cdZero]; ring0
    | succ m ih =>
        intro (a, b)
        dsimp only [cdDot, cdZero]; rw [ih a, ih b]; ring0
  have hdot1 : ∀ {m : Nat} (y : CD R m), cdDot cdOne y = cdRe y := by
    intro m
    induction m with
    | zero => intro y; dsimp only [cdDot, cdOne, cdRe]; ring0
    | succ m ih =>
        intro (a, b)
        dsimp only [cdDot, cdOne, cdRe]; rw [ih a, cdDot_comm cdZero b, hdot0 b]; ring0
  have hk : cdMul (cdEmbed x) (cdPerp : CD R (n + 1)) = (cdZero, x) := by
    dsimp only [cdEmbed, cdPerp, cdMul]
    apply Prod.ext
    · rw [cdMul_zero_right, cdMul_zero_right, cdSub_zero_right]
    · rw [cdMul_one_left, cdMul_zero_left, cdAdd_zero_right]
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    dsimp only [cdEmbed, cdPerp, cdMul, cdNeg]
    apply Prod.ext <;> dsimp only
    · rw [cdMul_zero_left, cdConj_zero, cdMul_zero_left, cdSub_zero_right, cdNeg_zero]
    · rw [cdMul_zero_left, cdMul_one_left, cdAdd_zero_left, himag]
  · dsimp only [cdEmbed, cdPerp, cdDot]
    rw [hdot0 x, cdDot_comm cdZero cdOne, hdot0 cdOne]; ring0
  · rw [hk]; dsimp only [cdEmbed, cdDot]
    rw [hdot0 x, cdDot_comm cdZero x, hdot0 x]; ring0
  · rw [hk]; dsimp only [cdPerp, cdDot]
    rw [hdot0 cdZero, hdot1 x, hre]; ring0
  · rw [hk]; dsimp only [cdOne, cdDot]
    rw [hdot0 cdOne, cdDot_comm cdZero x, hdot0 x]; ring0
  · rw [hk]; dsimp only [cdNormSq]
    rw [cdNormSq_zero]; ring0
  · rw [hk]; dsimp only [cdIsImag, cdConj, cdNeg]
    exact Prod.ext (by rw [cdConj_zero, cdNeg_zero]) rfl
  · rw [hk]
    have hre0 : ∀ {m : Nat}, cdRe (cdZero : CD R m) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => exact ih
    exact hre0

/-- Imaginary-axis triadic recurrence across every level of the tower:
    `old axes + one new perpendicular + their interaction = (2^n - 1) + 1 + (2^n - 1)`
    (`1 + 1 + 1 = 3` at `S³`, `3 + 1 + 3 = 7` at `S⁷`, `7 + 1 + 7 = 15` at `S¹⁵`). -/
theorem cdImagDim_triad_recurrence (n : Nat) :
    cdDim (n + 1) - 1 = (cdDim n - 1) + 1 + (cdDim n - 1) := by
  have hpos : 1 ≤ cdDim n := by
    induction n with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
        change 1 ≤ 2 * cdDim k
        rw [Nat.succ_mul, Nat.one_mul]
        exact Nat.le_trans ih (Nat.le_add_right _ _)
  have h1 : (cdDim n - 1) + 1 = cdDim n := nat_sub_add_cancel hpos
  change 2 * cdDim n - 1 = (cdDim n - 1) + 1 + (cdDim n - 1)
  rw [Nat.succ_mul, Nat.one_mul, h1]
  have hr : cdDim n + cdDim n = (cdDim n + (cdDim n - 1)) + 1 := by
    rw [Nat.add_assoc, h1]
  rw [hr, nat_add_sub_cancel]

/-- Minimal axioms of any unital norm-preserving composition algebra `A` over `R`
    (satisfied by every normed division algebra `ℝ, ℂ, ℍ, 𝕆`). -/
structure CompositionAlg (R : Type) [CommRing R] (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  smul : R → A → A
  mul  : A → A → A
  conj : A → A
  dot  : A → A → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_zero : ∀ x, smul 0 x = zero
  smul_one : ∀ x, smul 1 x = x
  smul_add_left : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_one_left : ∀ x, mul one x = x
  mul_one_right : ∀ x, mul x one = x
  mul_add_left : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_neg_left : ∀ x y, mul (neg x) y = neg (mul x y)
  mul_neg_right : ∀ x y, mul x (neg y) = neg (mul x y)
  conj_add : ∀ x y, conj (add x y) = add (conj x) (conj y)
  conj_neg : ∀ x, conj (neg x) = neg (conj x)
  conj_invol : ∀ x, conj (conj x) = x
  conj_mul : ∀ x y, conj (mul x y) = mul (conj y) (conj x)
  dot_comm : ∀ x y, dot x y = dot y x
  dot_add_left : ∀ x y z, dot (add x y) z = dot x z + dot y z
  dot_mul_left : ∀ x y z, dot (mul x y) z = dot y (mul (conj x) z)
  mul_conj_left : ∀ x z, mul x (mul (conj x) z) = smul (dot x x) z
  mul_conj_right : ∀ z x, mul (mul z (conj x)) x = smul (dot x x) z

/-- **Hurwitz–Albert Uniqueness of Cayley–Dickson Doubling:**
    In ANY unital norm-preserving composition algebra `A` over `R`, if `B ⊆ A` is a
    subalgebra (containing `one`, closed under `mul` and `conj`) and `l ∈ A` is ANY
    unit element perpendicular to `B` (`dot l l = 1`, `∀ x ∈ B, dot x l = 0`), then
    multiplication on `B ⊕ B·l` is UNIQUELY FORCED to be the exact Cayley–Dickson rule:
    `(a + b·l)(c + d·l) = (a·c - d̄·b) + (d·a + b·c̄)·l`. -/
theorem hurwitz_albert_doubling_unique {R : Type} [CommRing R] {A : Type}
    (C : CompositionAlg R A) (B : A → Prop)
    (hB_one : B C.one)
    (hB_mul : ∀ {x y}, B x → B y → B (C.mul x y))
    (hB_conj : ∀ {x}, B x → B (C.conj x))
    (l : A) (hl_unit : C.dot l l = 1) (hl_perp : ∀ {x}, B x → C.dot x l = 0)
    (a b c d : A) (ha : B a) (hb : B b) (hc : B c) (hd : B d) :
    C.mul (C.add a (C.mul b l)) (C.add c (C.mul d l)) =
      C.add (C.add (C.mul a c) (C.neg (C.mul (C.conj d) b)))
            (C.mul (C.add (C.mul d a) (C.mul b (C.conj c))) l) := by
  have hadd_zero_left : ∀ x, C.add C.zero x = x := fun x => by
    rw [C.add_comm, C.add_zero]
  have hadd_cancel : ∀ x y z, C.add x y = C.add x z → y = z := fun x y z h => by
    have h1 := congrArg (C.add (C.neg x)) h
    rw [← C.add_assoc, ← C.add_assoc, C.add_comm (C.neg x) x, C.add_neg,
        hadd_zero_left, hadd_zero_left] at h1
    exact h1
  have hneg_unique : ∀ x y, C.add x y = C.zero → x = C.neg y := fun x y h => by
    have h1 : C.add y x = C.add y (C.neg y) := by rw [C.add_comm, h, C.add_neg]
    exact hadd_cancel y x (C.neg y) h1
  have hneg_neg : ∀ x, C.neg (C.neg x) = x := fun x => by
    symm; exact hneg_unique x (C.neg x) (C.add_neg x)
  have hdot_add_right : ∀ x y z, C.dot x (C.add y z) = C.dot x y + C.dot x z := fun x y z => by
    rw [C.dot_comm, C.dot_add_left, C.dot_comm y x, C.dot_comm z x]
  have hpol_left : ∀ x y z,
      C.add (C.mul x (C.mul (C.conj y) z)) (C.mul y (C.mul (C.conj x) z)) =
        C.smul (2 * C.dot x y) z := by
    intro x y z
    have h := C.mul_conj_left (C.add x y) z
    rw [C.conj_add, C.mul_add_left, C.mul_add_left,
        C.mul_add_right, C.mul_add_right,
        C.mul_conj_left x z, C.mul_conj_left y z,
        C.dot_add_left, hdot_add_right, hdot_add_right, C.dot_comm y x] at h
    have h2 : C.dot x x + C.dot x y + (C.dot x y + C.dot y y) =
        C.dot x x + (2 * C.dot x y + C.dot y y) := by ring0
    rw [h2, C.smul_add_left, C.smul_add_left] at h
    have hrearr :
        C.add (C.add (C.smul (C.dot x x) z) (C.mul x (C.mul (C.conj y) z)))
              (C.add (C.mul y (C.mul (C.conj x) z)) (C.smul (C.dot y y) z)) =
        C.add (C.smul (C.dot x x) z)
              (C.add (C.add (C.mul x (C.mul (C.conj y) z)) (C.mul y (C.mul (C.conj x) z)))
                     (C.smul (C.dot y y) z)) := by
      rw [C.add_assoc, ← C.add_assoc (C.mul x (C.mul (C.conj y) z))]
    rw [hrearr] at h
    have h' := hadd_cancel (C.smul (C.dot x x) z) _ _ h
    rw [C.add_comm _ (C.smul (C.dot y y) z), C.add_comm (C.smul (2 * C.dot x y) z)] at h'
    exact hadd_cancel (C.smul (C.dot y y) z) _ _ h'
  have hpol_right : ∀ z x y,
      C.add (C.mul (C.mul z (C.conj y)) x) (C.mul (C.mul z (C.conj x)) y) =
        C.smul (2 * C.dot x y) z := by
    intro z x y
    have h := C.mul_conj_right z (C.add x y)
    rw [C.conj_add, C.mul_add_right, C.mul_add_right, C.mul_add_left, C.mul_add_left,
        C.mul_conj_right z x, C.mul_conj_right z y,
        C.dot_add_left, hdot_add_right, hdot_add_right, C.dot_comm y x] at h
    have h2 : C.dot x x + C.dot x y + (C.dot x y + C.dot y y) =
        C.dot x x + (2 * C.dot x y + C.dot y y) := by ring0
    rw [h2, C.smul_add_left, C.smul_add_left] at h
    have hrearr :
        C.add (C.add (C.smul (C.dot x x) z) (C.mul (C.mul z (C.conj y)) x))
              (C.add (C.mul (C.mul z (C.conj x)) y) (C.smul (C.dot y y) z)) =
        C.add (C.smul (C.dot x x) z)
              (C.add (C.add (C.mul (C.mul z (C.conj y)) x) (C.mul (C.mul z (C.conj x)) y))
                     (C.smul (C.dot y y) z)) := by
      rw [C.add_assoc, ← C.add_assoc (C.mul (C.mul z (C.conj y)) x)]
    rw [hrearr] at h
    have h' := hadd_cancel (C.smul (C.dot x x) z) _ _ h
    rw [C.add_comm _ (C.smul (C.dot y y) z), C.add_comm (C.smul (2 * C.dot x y) z)] at h'
    exact hadd_cancel (C.smul (C.dot y y) z) _ _ h'
  have hconj_one : C.conj C.one = C.one := by
    have h := C.conj_mul C.one (C.conj C.one)
    rw [C.mul_one_left, C.conj_invol, C.mul_one_left] at h
    exact h.symm
  have hconj_l : C.conj l = C.neg l := by
    have h := hpol_left C.one l C.one
    rw [C.mul_one_left, C.mul_one_right, hconj_one, C.mul_one_left, C.mul_one_right,
        hl_perp hB_one] at h
    have h0 : (2 : R) * 0 = 0 := by ring0
    rw [h0, C.smul_zero] at h
    exact hneg_unique (C.conj l) l h
  have hswap_l : ∀ {x}, B x → C.mul l x = C.mul (C.conj x) l := by
    intro x hx
    have h := hpol_left (C.conj x) l C.one
    rw [C.mul_one_right, C.mul_one_right, hconj_l, C.conj_invol,
        C.mul_neg_right, hl_perp (hB_conj hx)] at h
    have h0 : (2 : R) * 0 = 0 := by ring0
    rw [h0, C.smul_zero, C.add_comm] at h
    have h' := hneg_unique (C.mul l x) (C.neg (C.mul (C.conj x) l)) h
    rw [hneg_neg] at h'
    exact h'
  -- Forced cross term 1: a · (d · l) = (d · a) · l
  have h1 : C.mul a (C.mul d l) = C.mul (C.mul d a) l := by
    have h := hpol_left a l (C.conj d)
    rw [hconj_l, C.mul_neg_left, C.mul_neg_right, hl_perp ha] at h
    have h0 : (2 : R) * 0 = 0 := by ring0
    rw [h0, C.smul_zero, C.add_comm] at h
    have h' := hneg_unique (C.mul l (C.mul (C.conj a) (C.conj d)))
                           (C.neg (C.mul a (C.mul l (C.conj d)))) h
    rw [hneg_neg, hswap_l (hB_conj hd), C.conj_invol,
        hswap_l (hB_mul (hB_conj ha) (hB_conj hd)),
        C.conj_mul, C.conj_invol, C.conj_invol] at h'
    exact h'.symm
  -- Forced cross term 2: (b · l) · c = (b · c̄) · l
  have h2 : C.mul (C.mul b l) c = C.mul (C.mul b (C.conj c)) l := by
    have h := hpol_right b c l
    rw [hconj_l, C.mul_neg_right, C.mul_neg_left, hl_perp hc] at h
    have h0 : (2 : R) * 0 = 0 := by ring0
    rw [h0, C.smul_zero, C.add_comm] at h
    have h' := hneg_unique (C.mul (C.mul b (C.conj c)) l)
                           (C.neg (C.mul (C.mul b l) c)) h
    rw [hneg_neg] at h'
    exact h'.symm
  -- Forced cross term 3: (b · l) · (d · l) = -(d̄ · b)
  have h3 : C.mul (C.mul b l) (C.mul d l) = C.neg (C.mul (C.conj d) b) := by
    have hdot_db : C.dot (C.conj d) (C.mul b l) = 0 := by
      rw [C.dot_comm, C.dot_mul_left, C.dot_comm, hl_perp (hB_mul (hB_conj hb) (hB_conj hd))]
    have hconj_bl : C.conj (C.mul b l) = C.neg (C.mul b l) := by
      rw [C.conj_mul, hconj_l, C.mul_neg_left, hswap_l (hB_conj hb), C.conj_invol]
    have hbl_l : C.mul (C.mul b l) l = C.neg b := by
      have hm := C.mul_conj_right b l
      rw [hconj_l, C.mul_neg_right, C.mul_neg_left, hl_unit, C.smul_one] at hm
      have h' := congrArg C.neg hm
      rw [hneg_neg] at h'
      exact h'
    have h := hpol_left (C.conj d) (C.mul b l) l
    rw [hconj_bl, C.mul_neg_left, C.mul_neg_right, hbl_l, C.mul_neg_right, hneg_neg,
        C.conj_invol, hdot_db] at h
    have h0 : (2 : R) * 0 = 0 := by ring0
    rw [h0, C.smul_zero, C.add_comm] at h
    exact hneg_unique (C.mul (C.mul b l) (C.mul d l)) (C.mul (C.conj d) b) h
  -- Assemble the full bilinear expansion
  rw [C.mul_add_left, C.mul_add_right, C.mul_add_right, h1, h2, h3, C.mul_add_left]
  rw [C.add_assoc, C.add_comm (C.mul (C.mul b (C.conj c)) l),
      C.add_assoc, C.add_comm (C.mul (C.mul d a) l),
      C.add_assoc, ← C.add_assoc (C.mul a c),
      C.add_comm (C.mul (C.mul b (C.conj c)) l), C.add_assoc]

/-- Minimal inner-product algebra with bilinear multiplication and unit `one` — NO
    involution, NO alternativity, and NO global norm composition assumed. -/
structure TwoRefAlg (R : Type) [CommRing R] (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  smul : R → A → A
  mul  : A → A → A
  dot  : A → A → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_zero : ∀ x, smul 0 x = zero
  smul_one : ∀ x, smul 1 x = x
  smul_add_left : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  smul_add_right : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  smul_mul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  mul_one_left : ∀ x, mul one x = x
  mul_one_right : ∀ x, mul x one = x
  mul_add_left : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_smul_left : ∀ r x y, mul (smul r x) y = smul r (mul x y)
  mul_smul_right : ∀ r x y, mul x (smul r y) = smul r (mul x y)
  dot_comm : ∀ x y, dot x y = dot y x
  dot_add_left : ∀ x y z, dot (add x y) z = dot x z + dot y z
  dot_smul_left : ∀ r x y, dot (smul r x) y = r * dot x y
  dot_one : dot one one = 1
  dot_nondeg : ∀ x y, (∀ z, dot x z = dot y z) → x = y

/-- Derived conjugation `x̄ = 2⟨x, 1⟩·1 - x` inside any `TwoRefAlg` (not assumed as an axiom). -/
def TwoRefAlg.conj {R : Type} [CommRing R] {A : Type} (T : TwoRefAlg R A) (x : A) : A :=
  T.add (T.smul (2 * T.dot x T.one) T.one) (T.neg x)

/-- **Two-Reference Uniqueness of Cayley–Dickson Doubling (Survives at 16D and Beyond!):**
    In ANY inner-product algebra with bilinear multiplication and unit `1` (over ANY commutative
    ring `R` — NO involution, NO alternativity, NO global norm composition assumed), suppose for
    just the two reference directions `f ∈ {1, l}` (`‖l‖² = 1`, `l ⊥ B`), states indistinguishable
    on `f` remain indistinguishable after any common left or right multiplication:
      `x ⊥ f → x·z ⊥ f·z ∧ z·x ⊥ z·f`.
    Then multiplication on `B ⊕ B·l` is UNIQUELY FORCED to be the Cayley–Dickson rule:
      `(a + b·l)(c + d·l) = (a·c - d̄·b) + (d·a + b·c̄)·l`. -/
theorem two_reference_doubling_unique {R : Type} [CommRing R] {A : Type}
    (T : TwoRefAlg R A)
    (B : A → Prop)
    (hB_one : B T.one)
    (hB_add : ∀ {x y}, B x → B y → B (T.add x y))
    (hB_neg : ∀ {x}, B x → B (T.neg x))
    (hB_smul : ∀ (r : R) {x}, B x → B (T.smul r x))
    (hB_mul : ∀ {x y}, B x → B y → B (T.mul x y))
    (l : A) (hl_unit : T.dot l l = 1) (hl_perp : ∀ {x}, B x → T.dot x l = 0)
    (hkeep1_L : ∀ x z, T.dot x T.one = 0 → T.dot (T.mul x z) z = 0)
    (hkeep1_R : ∀ x z, T.dot x T.one = 0 → T.dot (T.mul z x) z = 0)
    (hkeepL_L : ∀ x z, T.dot x l = 0 → T.dot (T.mul x z) (T.mul l z) = 0)
    (hkeepL_R : ∀ x z, T.dot x l = 0 → T.dot (T.mul z x) (T.mul z l) = 0)
    (a b c d : A) (ha : B a) (hb : B b) (hc : B c) (hd : B d) :
    T.mul (T.add a (T.mul b l)) (T.add c (T.mul d l)) =
      T.add (T.add (T.mul a c) (T.neg (T.mul (T.conj d) b)))
            (T.mul (T.add (T.mul d a) (T.mul b (T.conj c))) l) := by
  -- Basic vector-space helpers
  have hadd_zero_left : ∀ x, T.add T.zero x = x := fun x => by
    rw [T.add_comm, T.add_zero]
  have hadd_cancel : ∀ x y z, T.add x y = T.add x z → y = z := fun x y z h => by
    have h1 := congrArg (T.add (T.neg x)) h
    rw [← T.add_assoc, ← T.add_assoc, T.add_comm (T.neg x) x, T.add_neg,
        hadd_zero_left, hadd_zero_left] at h1
    exact h1
  have hneg_unique : ∀ x y, T.add x y = T.zero → x = T.neg y := fun x y h => by
    have h1 : T.add y x = T.add y (T.neg y) := by rw [T.add_comm, h, T.add_neg]
    exact hadd_cancel y x (T.neg y) h1
  have hneg_neg : ∀ x, T.neg (T.neg x) = x := fun x => by
    symm; exact hneg_unique x (T.neg x) (T.add_neg x)
  have hsmul_neg1 : ∀ x, T.smul (-1 : R) x = T.neg x := fun x => by
    apply hneg_unique
    have h1 : T.add (T.smul (-1 : R) x) (T.smul (1 : R) x) = T.zero := by
      rw [← T.smul_add_left]
      have h0 : (-1 : R) + 1 = 0 := by ring0
      rw [h0, T.smul_zero]
    rw [T.smul_one] at h1
    exact h1
  have hneg_add : ∀ x y, T.neg (T.add x y) = T.add (T.neg x) (T.neg y) := fun x y => by
    rw [← hsmul_neg1, T.smul_add_right, hsmul_neg1, hsmul_neg1]
  have hmul_neg_left : ∀ x y, T.mul (T.neg x) y = T.neg (T.mul x y) := fun x y => by
    rw [← hsmul_neg1, T.mul_smul_left, hsmul_neg1]
  have hmul_neg_right : ∀ x y, T.mul x (T.neg y) = T.neg (T.mul x y) := fun x y => by
    rw [← hsmul_neg1, T.mul_smul_right, hsmul_neg1]
  have hdot_add_right : ∀ x y z, T.dot x (T.add y z) = T.dot x y + T.dot x z := fun x y z => by
    rw [T.dot_comm, T.dot_add_left, T.dot_comm y x, T.dot_comm z x]
  have hdot_smul_right : ∀ r x y, T.dot x (T.smul r y) = r * T.dot x y := fun r x y => by
    rw [T.dot_comm, T.dot_smul_left, T.dot_comm y x]
  have hdot_neg_left : ∀ x y, T.dot (T.neg x) y = -T.dot x y := fun x y => by
    rw [← hsmul_neg1, T.dot_smul_left]; ring0
  have hdot_neg_right : ∀ x y, T.dot x (T.neg y) = -T.dot x y := fun x y => by
    rw [T.dot_comm, hdot_neg_left, T.dot_comm]
  have hB_conj : ∀ {x}, B x → B (T.conj x) := fun hx =>
    hB_add (hB_smul _ hB_one) (hB_neg hx)
  have hconj_add : ∀ x y, T.conj (T.add x y) = T.add (T.conj x) (T.conj y) := fun x y => by
    apply T.dot_nondeg; intro w
    dsimp only [TwoRefAlg.conj]
    rw [T.dot_add_left, T.dot_add_left, T.dot_add_left, T.dot_add_left, T.dot_add_left,
        T.dot_smul_left, T.dot_smul_left, T.dot_smul_left,
        hdot_neg_left, hdot_neg_left, hdot_neg_left, T.dot_add_left]; ring0
  have hconj_smul : ∀ r x, T.conj (T.smul r x) = T.smul r (T.conj x) := fun r x => by
    apply T.dot_nondeg; intro w
    dsimp only [TwoRefAlg.conj]
    rw [T.dot_add_left, T.dot_smul_left, T.dot_smul_left, T.dot_smul_left,
        T.dot_add_left, T.dot_smul_left, hdot_neg_left, hdot_neg_left, T.dot_smul_left]; ring0
  have hconj_invol : ∀ x, T.conj (T.conj x) = x := fun x => by
    apply T.dot_nondeg; intro w
    dsimp only [TwoRefAlg.conj]
    rw [T.dot_add_left, T.dot_smul_left, T.dot_add_left, T.dot_smul_left, T.dot_one,
        hdot_neg_left, hdot_neg_left, T.dot_add_left, T.dot_smul_left, hdot_neg_left]; ring0
  have hconj_one : T.conj T.one = T.one := by
    apply T.dot_nondeg; intro w
    dsimp only [TwoRefAlg.conj]
    rw [T.dot_add_left, T.dot_smul_left, T.dot_one, hdot_neg_left]; ring0
  -- Step 1: First reference (1) determines the left and right adjoints
  have hdiag_L : ∀ x z, T.dot (T.mul x z) z = T.dot x T.one * T.dot z z := by
    intro x z
    let xp := T.add x (T.neg (T.smul (T.dot x T.one) T.one))
    have hxp : T.dot xp T.one = 0 := by
      dsimp only [xp]
      rw [T.dot_add_left, hdot_neg_left, T.dot_smul_left, T.dot_one]; ring0
    have h0 := hkeep1_L xp z hxp
    dsimp only [xp] at h0
    rw [T.mul_add_left, hmul_neg_left, T.mul_smul_left, T.mul_one_left,
        T.dot_add_left, hdot_neg_left, T.dot_smul_left] at h0
    have h1 : T.dot (T.mul x z) z = (T.dot (T.mul x z) z + -(T.dot x T.one * T.dot z z)) +
        T.dot x T.one * T.dot z z := by ring0
    rw [h1, h0]; ring0
  have hdiag_R : ∀ x z, T.dot (T.mul z x) z = T.dot x T.one * T.dot z z := by
    intro x z
    let xp := T.add x (T.neg (T.smul (T.dot x T.one) T.one))
    have hxp : T.dot xp T.one = 0 := by
      dsimp only [xp]
      rw [T.dot_add_left, hdot_neg_left, T.dot_smul_left, T.dot_one]; ring0
    have h0 := hkeep1_R xp z hxp
    dsimp only [xp] at h0
    rw [T.mul_add_right, hmul_neg_right, T.mul_smul_right, T.mul_one_right,
        T.dot_add_left, hdot_neg_left, T.dot_smul_left] at h0
    have h1 : T.dot (T.mul z x) z = (T.dot (T.mul z x) z + -(T.dot x T.one * T.dot z z)) +
        T.dot x T.one * T.dot z z := by ring0
    rw [h1, h0]; ring0
  have hadj_L : ∀ x y z, T.dot (T.mul x y) z = T.dot y (T.mul (T.conj x) z) := by
    intro x y z
    have h := hdiag_L x (T.add y z)
    rw [T.mul_add_right, T.dot_add_left, hdot_add_right, hdot_add_right,
        hdiag_L x y, hdiag_L x z, T.dot_add_left, hdot_add_right, hdot_add_right,
        T.dot_comm z y] at h
    dsimp only [TwoRefAlg.conj]
    rw [T.mul_add_left, hmul_neg_left, T.mul_smul_left, T.mul_one_left,
        hdot_add_right, hdot_neg_right, hdot_smul_right, T.dot_comm y (T.mul x z)]
    have hrearr :
        T.dot (T.mul x y) z - (2 * T.dot x T.one * T.dot y z + -T.dot (T.mul x z) y) =
        ((T.dot x T.one * T.dot y y + T.dot (T.mul x y) z) +
          (T.dot (T.mul x z) y + T.dot x T.one * T.dot z z)) -
        (T.dot x T.one * ((T.dot y y + T.dot y z) + (T.dot y z + T.dot z z))) := by ring0
    rw [h] at hrearr
    have hdiff0 : T.dot (T.mul x y) z - (2 * T.dot x T.one * T.dot y z + -T.dot (T.mul x z) y) = 0 := by
      rw [hrearr]; ring0
    exact r_sub_eq_zero_iff hdiff0
  have hadj_R : ∀ x y z, T.dot (T.mul y x) z = T.dot y (T.mul z (T.conj x)) := by
    intro x y z
    have h := hdiag_R x (T.add y z)
    rw [T.mul_add_left, T.dot_add_left, hdot_add_right, hdot_add_right,
        hdiag_R x y, hdiag_R x z, T.dot_add_left, hdot_add_right, hdot_add_right,
        T.dot_comm z y] at h
    dsimp only [TwoRefAlg.conj]
    rw [T.mul_add_right, hmul_neg_right, T.mul_smul_right, T.mul_one_right,
        hdot_add_right, hdot_neg_right, hdot_smul_right, T.dot_comm y (T.mul z x)]
    have hrearr :
        T.dot (T.mul y x) z - (2 * T.dot x T.one * T.dot y z + -T.dot (T.mul z x) y) =
        ((T.dot x T.one * T.dot y y + T.dot (T.mul y x) z) +
          (T.dot (T.mul z x) y + T.dot x T.one * T.dot z z)) -
        (T.dot x T.one * ((T.dot y y + T.dot y z) + (T.dot y z + T.dot z z))) := by ring0
    rw [h] at hrearr
    have hdiff0 : T.dot (T.mul y x) z - (2 * T.dot x T.one * T.dot y z + -T.dot (T.mul z x) y) = 0 := by
      rw [hrearr]; ring0
    exact r_sub_eq_zero_iff hdiff0
  have hmul_conj_L : ∀ x, T.mul (T.conj x) x = T.smul (T.dot x x) T.one := by
    intro x
    apply T.dot_nondeg; intro y
    rw [hadj_L, hconj_invol, T.dot_comm, hdiag_R y x, T.dot_smul_left, T.dot_comm y T.one]; ring0
  have hl_one : T.dot l T.one = 0 := by
    rw [T.dot_comm]; exact hl_perp hB_one
  have hconj_l : T.conj l = T.neg l := by
    apply T.dot_nondeg; intro w
    dsimp only [TwoRefAlg.conj]
    rw [T.dot_add_left, T.dot_smul_left, hl_one, hdot_neg_left]; ring0
  have hl_sq : T.mul l l = T.neg T.one := by
    have h := hmul_conj_L l
    rw [hconj_l, hmul_neg_left, hl_unit, T.smul_one] at h
    have h' := congrArg T.neg h
    rw [hneg_neg] at h'
    exact h'
  have hconj_mul : ∀ x y, T.conj (T.mul x y) = T.mul (T.conj y) (T.conj x) := by
    have himag : ∀ u v, T.dot u T.one = 0 → T.dot v T.one = 0 →
        T.conj (T.mul u v) = T.mul (T.conj v) (T.conj u) := by
      intro u v hu hv
      have hcu : T.conj u = T.neg u := by
        apply T.dot_nondeg; intro w
        dsimp only [TwoRefAlg.conj]
        rw [T.dot_add_left, T.dot_smul_left, hu, hdot_neg_left]; ring0
      have hcv : T.conj v = T.neg v := by
        apply T.dot_nondeg; intro w
        dsimp only [TwoRefAlg.conj]
        rw [T.dot_add_left, T.dot_smul_left, hv, hdot_neg_left]; ring0
      have hsum := hmul_conj_L (T.add u v)
      have hu2 : T.neg (T.mul u u) = T.smul (T.dot u u) T.one := by
        have h := hmul_conj_L u; rw [hcu, hmul_neg_left] at h; exact h
      have hv2 : T.neg (T.mul v v) = T.smul (T.dot v v) T.one := by
        have h := hmul_conj_L v; rw [hcv, hmul_neg_left] at h; exact h
      have hdot_uv : T.dot (T.mul u v) T.one = -T.dot u v := by
        rw [hadj_L, hcu, hmul_neg_left, T.mul_one_right, hdot_neg_right, T.dot_comm]
      apply T.dot_nondeg; intro w
      have hsw := congrArg (fun p => T.dot p w) hsum
      have huw := congrArg (fun p => T.dot p w) hu2
      have hvw := congrArg (fun p => T.dot p w) hv2
      rw [hconj_add, hcu, hcv, T.mul_add_left, T.mul_add_right, T.mul_add_right,
          hmul_neg_left, hmul_neg_left, hmul_neg_left, hmul_neg_left,
          T.dot_add_left, T.dot_add_left, T.dot_add_left,
          hdot_neg_left, hdot_neg_left, hdot_neg_left, hdot_neg_left,
          T.dot_smul_left, T.dot_add_left, hdot_add_right, hdot_add_right,
          T.dot_comm v u] at hsw
      rw [hdot_neg_left, T.dot_smul_left] at huw hvw
      rw [hcu, hcv, hmul_neg_left, hmul_neg_right, hneg_neg]
      dsimp only [TwoRefAlg.conj]
      rw [hdot_uv, T.dot_add_left, T.dot_smul_left, hdot_neg_left]
      have hdiff :
          (2 * -T.dot u v * T.dot T.one w + -T.dot (T.mul u v) w) - T.dot (T.mul v u) w =
          ((-T.dot (T.mul u u) w + -T.dot (T.mul u v) w) +
            (-T.dot (T.mul v u) w + -T.dot (T.mul v v) w)) -
          (((T.dot u u + T.dot u v) + (T.dot u v + T.dot v v)) * T.dot T.one w) -
          (-T.dot (T.mul u u) w - T.dot u u * T.dot T.one w) -
          (-T.dot (T.mul v v) w - T.dot v v * T.dot T.one w) := by ring0
      rw [hsw, huw, hvw] at hdiff
      have hdiff0 : (2 * -T.dot u v * T.dot T.one w + -T.dot (T.mul u v) w) - T.dot (T.mul v u) w = 0 := by
        rw [hdiff]; ring0
      exact r_sub_eq_zero_iff hdiff0
    intro x y
    let rx := T.dot x T.one
    let ry := T.dot y T.one
    let ux := T.add x (T.neg (T.smul rx T.one))
    let uy := T.add y (T.neg (T.smul ry T.one))
    have hux : T.dot ux T.one = 0 := by
      dsimp only [ux, rx]; rw [T.dot_add_left, hdot_neg_left, T.dot_smul_left, T.dot_one]; ring0
    have huy : T.dot uy T.one = 0 := by
      dsimp only [uy, ry]; rw [T.dot_add_left, hdot_neg_left, T.dot_smul_left, T.dot_one]; ring0
    have hx_eq : x = T.add (T.smul rx T.one) ux := by
      apply T.dot_nondeg; intro w
      dsimp only [ux]; rw [T.dot_add_left, T.dot_add_left, hdot_neg_left, T.dot_smul_left]; ring0
    have hy_eq : y = T.add (T.smul ry T.one) uy := by
      apply T.dot_nondeg; intro w
      dsimp only [uy]; rw [T.dot_add_left, T.dot_add_left, hdot_neg_left, T.dot_smul_left]; ring0
    have hxy : T.mul x y =
        T.add (T.add (T.smul (rx * ry) T.one) (T.smul rx uy))
              (T.add (T.smul ry ux) (T.mul ux uy)) := by
      have h0 : T.mul x y = T.mul (T.add (T.smul rx T.one) ux) (T.add (T.smul ry T.one) uy) := by
        rw [← hx_eq, ← hy_eq]
      rw [h0, T.mul_add_left (T.smul rx T.one) ux,
          T.mul_add_right (T.smul rx T.one) (T.smul ry T.one) uy,
          T.mul_add_right ux (T.smul ry T.one) uy,
          T.mul_smul_left, T.mul_smul_right, T.mul_smul_left, T.mul_smul_right,
          T.mul_one_left, T.mul_one_left, T.mul_one_right, T.smul_mul]
    have hcycx : T.mul (T.conj y) (T.conj x) =
        T.add (T.add (T.smul (ry * rx) T.one) (T.smul ry (T.conj ux)))
              (T.add (T.smul rx (T.conj uy)) (T.mul (T.conj uy) (T.conj ux))) := by
      have h0 : T.mul (T.conj y) (T.conj x) =
          T.mul (T.conj (T.add (T.smul ry T.one) uy)) (T.conj (T.add (T.smul rx T.one) ux)) := by
        rw [← hx_eq, ← hy_eq]
      rw [h0, hconj_add (T.smul ry T.one) uy, hconj_add (T.smul rx T.one) ux,
          hconj_smul ry T.one, hconj_smul rx T.one, hconj_one,
          T.mul_add_left (T.smul ry T.one) (T.conj uy),
          T.mul_add_right (T.smul ry T.one) (T.smul rx T.one) (T.conj ux),
          T.mul_add_right (T.conj uy) (T.smul rx T.one) (T.conj ux),
          T.mul_smul_left, T.mul_smul_right, T.mul_smul_left, T.mul_smul_right,
          T.mul_one_left, T.mul_one_left, T.mul_one_right, T.smul_mul]
    rw [hxy, hcycx, hconj_add, hconj_add, hconj_add, hconj_smul, hconj_smul, hconj_smul,
        hconj_one, himag ux uy hux huy]
    apply T.dot_nondeg; intro w
    rw [T.dot_add_left, T.dot_add_left, T.dot_add_left, T.dot_add_left,
        T.dot_add_left, T.dot_add_left,
        T.dot_smul_left, T.dot_smul_left, T.dot_smul_left,
        T.dot_smul_left]
    ring0
  -- Step 2: Second reference (l) fixes how l moves through products
  have hcomm_L : ∀ x z, T.dot x l = 0 → T.mul x (T.mul l z) = T.mul l (T.mul (T.conj x) z) := by
    intro x z hxl
    have hcx_l : T.dot (T.conj x) l = 0 := by
      dsimp only [TwoRefAlg.conj]
      rw [T.dot_add_left, T.dot_smul_left, hdot_neg_left, hl_perp hB_one, hxl]; ring0
    have hpol : ∀ u w, T.dot (T.mul (T.conj x) u) (T.mul l w) +
                       T.dot (T.mul (T.conj x) w) (T.mul l u) = 0 := by
      intro u w
      have h := hkeepL_L (T.conj x) (T.add u w) hcx_l
      rw [T.mul_add_right, T.mul_add_right, T.dot_add_left, hdot_add_right, hdot_add_right,
          hkeepL_L (T.conj x) u hcx_l, hkeepL_L (T.conj x) w hcx_l] at h
      have h1 : T.dot (T.mul (T.conj x) u) (T.mul l w) + T.dot (T.mul (T.conj x) w) (T.mul l u) =
          (0 + T.dot (T.mul (T.conj x) u) (T.mul l w)) + (T.dot (T.mul (T.conj x) w) (T.mul l u) + 0) := by ring0
      rw [h1, h]
    apply T.dot_nondeg; intro w
    have h := hpol z w
    have ht1 : T.dot (T.mul (T.conj x) z) (T.mul l w) = -T.dot (T.mul l (T.mul (T.conj x) z)) w := by
      rw [T.dot_comm, hadj_L l w (T.mul (T.conj x) z), hconj_l, hmul_neg_left,
          hdot_neg_right, T.dot_comm]
    have ht2 : T.dot (T.mul (T.conj x) w) (T.mul l z) = T.dot (T.mul x (T.mul l z)) w := by
      rw [hadj_L (T.conj x) w (T.mul l z), hconj_invol, T.dot_comm]
    rw [ht1, ht2] at h
    have hdiff : T.dot (T.mul x (T.mul l z)) w - T.dot (T.mul l (T.mul (T.conj x) z)) w =
        -T.dot (T.mul l (T.mul (T.conj x) z)) w + T.dot (T.mul x (T.mul l z)) w := by ring0
    rw [h] at hdiff
    exact r_sub_eq_zero_iff hdiff
  have hcomm_R : ∀ x z, T.dot x l = 0 → T.mul (T.mul z l) x = T.mul (T.mul z (T.conj x)) l := by
    intro x z hxl
    have hcx_l : T.dot (T.conj x) l = 0 := by
      dsimp only [TwoRefAlg.conj]
      rw [T.dot_add_left, T.dot_smul_left, hdot_neg_left, hl_perp hB_one, hxl]; ring0
    have hpol : ∀ u w, T.dot (T.mul u (T.conj x)) (T.mul w l) +
                       T.dot (T.mul w (T.conj x)) (T.mul u l) = 0 := by
      intro u w
      have h := hkeepL_R (T.conj x) (T.add u w) hcx_l
      rw [T.mul_add_left, T.mul_add_left, T.dot_add_left, hdot_add_right, hdot_add_right,
          hkeepL_R (T.conj x) u hcx_l, hkeepL_R (T.conj x) w hcx_l] at h
      have h1 : T.dot (T.mul u (T.conj x)) (T.mul w l) + T.dot (T.mul w (T.conj x)) (T.mul u l) =
          (0 + T.dot (T.mul u (T.conj x)) (T.mul w l)) + (T.dot (T.mul w (T.conj x)) (T.mul u l) + 0) := by ring0
      rw [h1, h]
    apply T.dot_nondeg; intro w
    have h := hpol z w
    have ht1 : T.dot (T.mul z (T.conj x)) (T.mul w l) = -T.dot (T.mul (T.mul z (T.conj x)) l) w := by
      rw [T.dot_comm, hadj_R l w (T.mul z (T.conj x)), hconj_l, hmul_neg_right,
          hdot_neg_right, T.dot_comm]
    have ht2 : T.dot (T.mul w (T.conj x)) (T.mul z l) = T.dot (T.mul (T.mul z l) x) w := by
      rw [hadj_R (T.conj x) w (T.mul z l), hconj_invol, T.dot_comm]
    rw [ht1, ht2] at h
    have hdiff : T.dot (T.mul (T.mul z l) x) w - T.dot (T.mul (T.mul z (T.conj x)) l) w =
        -T.dot (T.mul (T.mul z (T.conj x)) l) w + T.dot (T.mul (T.mul z l) x) w := by ring0
    rw [h] at hdiff
    exact r_sub_eq_zero_iff hdiff
  -- Prove (z · l) · l = -z for all z
  have hR_l_sq : ∀ z, T.mul (T.mul z l) l = T.neg z := by
    have hR_comm_sq : ∀ x z, T.mul (T.mul (T.mul z l) l) x = T.mul (T.mul (T.mul z x) l) l := by
      intro x z
      let xp := T.add x (T.neg (T.smul (T.dot x l) l))
      have hxp : T.dot xp l = 0 := by
        dsimp only [xp]; rw [T.dot_add_left, hdot_neg_left, T.dot_smul_left, hl_unit]; ring0
      have hcxp : T.dot (T.conj xp) l = 0 := by
        dsimp only [TwoRefAlg.conj]
        rw [T.dot_add_left, T.dot_smul_left, hdot_neg_left, hl_perp hB_one, hxp]; ring0
      have hstep : T.mul (T.mul (T.mul z l) l) xp = T.mul (T.mul (T.mul z xp) l) l := by
        rw [hcomm_R xp (T.mul z l) hxp, hcomm_R (T.conj xp) z hcxp, hconj_invol]
      have hx_eq : x = T.add xp (T.smul (T.dot x l) l) := by
        apply T.dot_nondeg; intro w
        dsimp only [xp]; rw [T.dot_add_left, T.dot_add_left, hdot_neg_left, T.dot_smul_left]; ring0
      have hL_eq : T.mul (T.mul (T.mul z l) l) x =
          T.mul (T.mul (T.mul z l) l) (T.add xp (T.smul (T.dot x l) l)) := by rw [← hx_eq]
      have hR_eq : T.mul (T.mul (T.mul z x) l) l =
          T.mul (T.mul (T.mul z (T.add xp (T.smul (T.dot x l) l))) l) l := by rw [← hx_eq]
      rw [hL_eq, hR_eq, T.mul_add_right (T.mul (T.mul z l) l) xp,
          T.mul_add_right z xp, T.mul_add_left (T.mul z xp),
          T.mul_add_left (T.mul (T.mul z xp) l),
          T.mul_smul_right, T.mul_smul_right, T.mul_smul_left, T.mul_smul_left, hstep]
    intro z
    have h := hR_comm_sq z T.one
    rw [T.mul_one_left, T.mul_one_left, hl_sq, hmul_neg_left, T.mul_one_left] at h
    exact h.symm
  -- Step 4: Derive the three forced cross terms
  have hswap_l : ∀ {x}, B x → T.mul x l = T.mul l (T.conj x) := by
    intro x hx
    have h := hcomm_L x T.one (hl_perp hx)
    rw [T.mul_one_right, T.mul_one_right] at h; exact h
  -- Cross term 1 (for any u, v ∈ B): u · (v · l) = (v · u) · l
  have hcross1 : ∀ {u v}, B u → B v → T.mul u (T.mul v l) = T.mul (T.mul v u) l := by
    intro u v hu hv
    rw [hswap_l hv, hcomm_L u (T.conj v) (hl_perp hu)]
    have hvu : B (T.mul v u) := hB_mul hv hu
    rw [hswap_l hvu, hconj_mul]
  have h1 : T.mul a (T.mul d l) = T.mul (T.mul d a) l := hcross1 ha hd
  -- Cross term 2: (b · l) · c = (b · c̄) · l
  have h2 : T.mul (T.mul b l) c = T.mul (T.mul b (T.conj c)) l :=
    hcomm_R c b (hl_perp hc)
  -- Cross term 3: (b · l) · (d · l) = -(d̄ · b)
  have h3 : T.mul (T.mul b l) (T.mul d l) = T.neg (T.mul (T.conj d) b) := by
    have hR_gen : ∀ x z,
        T.mul (T.mul z l) x = T.add (T.mul (T.mul z (T.conj x)) l) (T.neg (T.smul (2 * T.dot x l) z)) := by
      intro x z
      let xp := T.add x (T.neg (T.smul (T.dot x l) l))
      have hxp : T.dot xp l = 0 := by
        dsimp only [xp]; rw [T.dot_add_left, hdot_neg_left, T.dot_smul_left, hl_unit]; ring0
      have hx_eq : x = T.add xp (T.smul (T.dot x l) l) := by
        apply T.dot_nondeg; intro w
        dsimp only [xp]; rw [T.dot_add_left, T.dot_add_left, hdot_neg_left, T.dot_smul_left]; ring0
      have hcx_eq : T.conj x = T.add (T.conj xp) (T.neg (T.smul (T.dot x l) l)) := by
        apply T.dot_nondeg; intro w
        dsimp only [TwoRefAlg.conj, xp]
        rw [T.dot_add_left, T.dot_smul_left, hdot_neg_left,
            T.dot_add_left, T.dot_add_left, T.dot_smul_left,
            T.dot_add_left, hdot_neg_left, T.dot_smul_left, hl_one,
            hdot_neg_left, T.dot_add_left, hdot_neg_left, T.dot_smul_left]
        ring0
      have hL_part : T.mul (T.mul z l) x = T.add (T.mul (T.mul z (T.conj xp)) l) (T.smul (T.dot x l) (T.neg z)) := by
        have h0 : T.mul (T.mul z l) x = T.mul (T.mul z l) (T.add xp (T.smul (T.dot x l) l)) := by
          rw [← hx_eq]
        rw [h0, T.mul_add_right, T.mul_smul_right, hR_l_sq z, hcomm_R xp z hxp]
      have hR_part : T.mul (T.mul z (T.conj x)) l =
          T.add (T.mul (T.mul z (T.conj xp)) l) (T.neg (T.smul (T.dot x l) (T.neg z))) := by
        have h0 : T.mul (T.mul z (T.conj x)) l =
            T.mul (T.mul z (T.add (T.conj xp) (T.neg (T.smul (T.dot x l) l)))) l := by
          rw [← hcx_eq]
        rw [h0, T.mul_add_right, hmul_neg_right, T.mul_smul_right,
            T.mul_add_left, hmul_neg_left, T.mul_smul_left, hR_l_sq z]
      rw [hL_part, hR_part]
      apply T.dot_nondeg; intro w
      rw [T.dot_add_left, T.dot_smul_left, hdot_neg_left,
          T.dot_add_left, T.dot_add_left, hdot_neg_left, T.dot_smul_left, hdot_neg_left,
          hdot_neg_left, T.dot_smul_left]; ring0
    have hdl_one : T.dot (T.mul d l) T.one = 0 := by
      rw [hadj_L, T.mul_one_right, T.dot_comm, hl_perp (hB_conj hd)]
    have hconj_dl : T.conj (T.mul d l) = T.neg (T.mul d l) := by
      apply T.dot_nondeg; intro w
      dsimp only [TwoRefAlg.conj]
      rw [T.dot_add_left, T.dot_smul_left, hdl_one, hdot_neg_left]; ring0
    have hdl_l : T.dot (T.mul d l) l = T.dot d T.one := by
      rw [hadj_R, hconj_l, hmul_neg_right, hl_sq, hneg_neg]
    have hstep := hR_gen (T.mul d l) b
    rw [hconj_dl, hmul_neg_right, hmul_neg_left, hcross1 hb hd, hR_l_sq (T.mul d b), hneg_neg, hdl_l] at hstep
    rw [hstep]
    apply T.dot_nondeg; intro w
    dsimp only [TwoRefAlg.conj]
    rw [T.mul_add_left, hmul_neg_left, T.mul_smul_left, T.mul_one_left,
        T.dot_add_left, hdot_neg_left, T.dot_smul_left,
        hdot_neg_left, T.dot_add_left, T.dot_smul_left, hdot_neg_left]; ring0
  -- Assemble all four bilinear terms
  rw [T.mul_add_left, T.mul_add_right, T.mul_add_right, h1, h2, h3, T.mul_add_left]
  apply T.dot_nondeg; intro w
  rw [T.dot_add_left, T.dot_add_left, T.dot_add_left,
      T.dot_add_left, T.dot_add_left, T.dot_add_left]; ring0

/-- **Consistency of the Two-Reference Distinction Rule Across ALL `n : Nat` (`16D, 32D, ...`):**
    Even past `8D` where global norm composition fails, EVERY Cayley–Dickson level `CD R n`
    satisfies both left/right conjugate adjointness (`⟨xy, z⟩ = ⟨y, x̄z⟩ = ⟨x, zȳ⟩`) AND exact
    `1`- and `ℓ`-reading preservation under every common left or right multiplication. -/
theorem cd_two_reference_consistent_all {R : Type} [CommRing R] : {n : Nat} →
    (∀ x y z : CD R n, cdDot (cdMul x y) z = cdDot y (cdMul (cdConj x) z)) ∧
    (∀ x y z : CD R n, cdDot (cdMul x y) z = cdDot x (cdMul z (cdConj y))) ∧
    (∀ x z : CD R (n + 1), cdDot x cdOne = 0 →
      cdDot (cdMul x z) z = 0 ∧ cdDot (cdMul z x) z = 0) ∧
    (∀ x z : CD R (n + 1), cdDot x cdPerp = 0 →
      cdDot (cdMul x z) (cdMul cdPerp z) = 0 ∧ cdDot (cdMul z x) (cdMul z cdPerp) = 0) := by
  have hdot_add_L : ∀ {m : Nat} (u v w : CD R m), cdDot (cdAdd u v) w = cdDot u w + cdDot v w := by
    intro m; induction m with
    | zero => intro u v w; dsimp only [cdDot, cdAdd]; ring0
    | succ j ih => intro (u1, u2) (v1, v2) (w1, w2); dsimp only [cdDot, cdAdd]; rw [ih, ih]; ring0
  have hdot_sub_L : ∀ {m : Nat} (u v w : CD R m), cdDot (cdSub u v) w = cdDot u w - cdDot v w := by
    intro m; induction m with
    | zero => intro u v w; dsimp only [cdDot, cdSub]; ring0
    | succ j ih => intro (u1, u2) (v1, v2) (w1, w2); dsimp only [cdDot, cdSub]; rw [ih, ih]; ring0
  have hdot_neg_L : ∀ {m : Nat} (u v : CD R m), cdDot (cdNeg u) v = -cdDot u v := by
    intro m; induction m with
    | zero => intro u v; dsimp only [cdDot, cdNeg]; ring0
    | succ j ih => intro (u1, u2) (v1, v2); dsimp only [cdDot, cdNeg]; rw [ih, ih]; ring0
  have hdot_conj : ∀ {m : Nat} (u v : CD R m), cdDot (cdConj u) (cdConj v) = cdDot u v := by
    intro m; induction m with
    | zero => intro u v; rfl
    | succ j ih =>
        intro (u1, u2) (v1, v2)
        dsimp only [cdDot, cdConj]
        rw [ih, hdot_neg_L, cdDot_comm u2 (cdNeg v2), hdot_neg_L, cdDot_comm v2 u2]; ring0
  have hadj : ∀ {m : Nat},
      (∀ x y z : CD R m, cdDot (cdMul x y) z = cdDot y (cdMul (cdConj x) z)) ∧
      (∀ x y z : CD R m, cdDot (cdMul x y) z = cdDot x (cdMul z (cdConj y))) := by
    intro m
    induction m with
    | zero =>
        exact ⟨fun x y z => by dsimp only [cdDot, cdMul, cdConj]; ring0,
               fun x y z => by dsimp only [cdDot, cdMul, cdConj]; ring0⟩
    | succ k ih =>
        have hL : ∀ x y z : CD R (k + 1), cdDot (cdMul x y) z = cdDot y (cdMul (cdConj x) z) := by
          intro (a, b) (c, d) (r, s)
          dsimp only [cdMul, cdConj, cdDot]
          rw [hdot_sub_L, hdot_add_L, cdDot_comm c, cdDot_comm d,
              hdot_sub_L, hdot_add_L, cdMul_neg_left, cdMul_neg_right,
              hdot_neg_L, hdot_neg_L]
          have h1 : cdDot (cdMul a c) r = cdDot (cdMul (cdConj a) r) c := by
            rw [ih.1 a c r, cdDot_comm]
          have h2 : cdDot (cdMul (cdConj d) b) r = cdDot (cdMul b (cdConj r)) d := by
            rw [ih.2 (cdConj d) b r, ← hdot_conj (cdConj d) (cdMul r (cdConj b)),
                cdConj_involutive, cdConj_mul, cdConj_involutive, cdDot_comm]
          have h3 : cdDot (cdMul d a) s = cdDot (cdMul s (cdConj a)) d := by
            rw [ih.2 d a s, cdDot_comm]
          have h4 : cdDot (cdMul b (cdConj c)) s = cdDot (cdMul (cdConj s) b) c := by
            rw [ih.1 b (cdConj c) s, ← hdot_conj (cdConj c) (cdMul (cdConj b) s),
                cdConj_involutive, cdConj_mul, cdConj_involutive, cdDot_comm]
          rw [h1, h2, h3, h4]
          ring0
        have hR : ∀ x y z : CD R (k + 1), cdDot (cdMul x y) z = cdDot x (cdMul z (cdConj y)) := by
          intro x y z
          rw [← hdot_conj (cdMul x y) z, cdConj_mul, hL (cdConj y) (cdConj x) (cdConj z),
              cdConj_involutive, ← hdot_conj (cdConj x) (cdMul y (cdConj z)),
              cdConj_involutive, cdConj_mul, cdConj_involutive]
        exact ⟨hL, hR⟩
  have hsc : ∀ {m : Nat} (s : R) (u v : CD R m), cdDot (cdScale s u) v = s * cdDot u v := by
    intro m s; induction m with
    | zero => intro u v; dsimp only [cdDot, cdScale]; ring0
    | succ m ih => intro (u1, u2) (v1, v2); dsimp only [cdDot, cdScale]; rw [ih, ih]; ring0
  have hsz : ∀ {m : Nat} (s : R), cdScale s (cdZero : CD R m) = cdZero := by
    intro m s; induction m with
    | zero => dsimp only [cdScale, cdZero]; ring0
    | succ m ih => exact Prod.ext ih ih
  intro n
  refine ⟨hadj.1, hadj.2, ?_, ?_⟩
  · intro x z hx1
    constructor
    · rw [hadj.2 x z z, cdDot_comm, (cd_mul_conj_self z).1, hsc, cdDot_comm cdOne x, hx1]; ring0
    · rw [hadj.1 z x z, cdDot_comm, (cd_mul_conj_self z).2, hsc, cdDot_comm cdOne x, hx1]; ring0
  · intro x z hxl
    have hL_perp : cdMul (cdMul (cdPerp : CD R (n + 1)) z) (cdConj z) =
                   cdScale (cdNormSq z) cdPerp := by
      rcases z with ⟨p, q⟩
      have h1 : cdMul (cdPerp : CD R (n + 1)) (p, q) = (cdNeg (cdConj q), cdConj p) := by
        dsimp only [cdPerp, cdMul]
        apply Prod.ext <;> dsimp only
        · rw [cdMul_zero_left, cdMul_one_right, cdSub_eq_add_neg, cdAdd_zero_left]
        · rw [cdMul_zero_right, cdMul_one_left, cdAdd_zero_left]
      rw [h1]
      dsimp only [cdPerp, cdMul, cdConj, cdScale, cdNormSq]
      apply Prod.ext <;> dsimp only
      · rw [cdMul_neg_left, cdConj_neg, cdMul_neg_left, cdSub_self, hsz]
      · rw [cdMul_neg_left, cdMul_neg_right, cdNeg_neg, cdConj_involutive,
            (cd_mul_conj_self q).1, (cd_mul_conj_self p).2, ← cdScale_add_left]
        have hcm : cdNormSq q + cdNormSq p = cdNormSq p + cdNormSq q := by ring0
        rw [hcm]
    have hR_perp : cdMul (cdConj z) (cdMul z (cdPerp : CD R (n + 1))) =
                   cdScale (cdNormSq z) cdPerp := by
      rcases z with ⟨p, q⟩
      have h1 : cdMul (p, q) (cdPerp : CD R (n + 1)) = (cdNeg q, p) := by
        dsimp only [cdPerp, cdMul]
        apply Prod.ext <;> dsimp only
        · rw [cdMul_zero_right, cdConj_one, cdMul_one_left, cdSub_eq_add_neg, cdAdd_zero_left]
        · rw [cdMul_one_left, cdConj_zero, cdMul_zero_right, cdAdd_zero_right]
      rw [h1]
      dsimp only [cdPerp, cdMul, cdConj, cdScale, cdNormSq]
      apply Prod.ext <;> dsimp only
      · rw [cdMul_neg_right, cdSub_self, hsz]
      · rw [cdConj_neg, cdMul_neg_left, cdMul_neg_right, cdNeg_neg,
            (cd_mul_conj_self p).1, (cd_mul_conj_self q).1, ← cdScale_add_left]
    constructor
    · rw [hadj.2 x z (cdMul cdPerp z), hL_perp, cdDot_comm, hsc, cdDot_comm cdPerp x, hxl]; ring0
    · rw [hadj.1 z x (cdMul z cdPerp), hR_perp, cdDot_comm, hsc, cdDot_comm cdPerp x, hxl]; ring0

/-- **Order at Level `n` Becomes Grouping/Context at Level `n + 1`:**
    Under the doubling rule, `(ab)ℓ = (0, ab)` while `a(bℓ) = (0, ba)`, so
    associativity with the new perpendicular unit `ℓ` holds if and only if
    commutativity held one level below (`ab ≠ ba ↔ (ab)ℓ ≠ a(bℓ)`). -/
theorem cd_order_iff_next_grouping {R : Type} [CommRing R] {n : Nat} (a b : CD R n) :
    (cdMul (cdMul (cdEmbed a) (cdEmbed b)) (cdPerp : CD R (n + 1)) =
     cdMul (cdEmbed a) (cdMul (cdEmbed b) (cdPerp : CD R (n + 1)))) ↔
    cdMul a b = cdMul b a := by
  have hL : cdMul (cdMul (cdEmbed a) (cdEmbed b)) (cdPerp : CD R (n + 1)) = (cdZero, cdMul a b) := by
    rw [← cdEmbed_mul]
    dsimp only [cdEmbed, cdPerp, cdMul]
    apply Prod.ext
    · rw [cdMul_zero_right, cdMul_zero_right, cdSub_zero_right]
    · rw [cdMul_one_left, cdMul_zero_left, cdAdd_zero_right]
  have hR : cdMul (cdEmbed a) (cdMul (cdEmbed b) (cdPerp : CD R (n + 1))) = (cdZero, cdMul b a) := by
    have hb : cdMul (cdEmbed b) (cdPerp : CD R (n + 1)) = (cdZero, b) := by
      dsimp only [cdEmbed, cdPerp, cdMul]
      apply Prod.ext
      · rw [cdMul_zero_right, cdMul_zero_right, cdSub_zero_right]
      · rw [cdMul_one_left, cdMul_zero_left, cdAdd_zero_right]
    rw [hb]
    dsimp only [cdEmbed, cdMul]
    apply Prod.ext
    · rw [cdMul_zero_right, cdMul_zero_right, cdSub_zero_right]
    · rw [cdMul_zero_left, cdAdd_zero_right]
  rw [hL, hR]
  exact ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext rfl h⟩

/-! ## 5. The Exact Breakdown Ladder (`R → C → H → O → S`) -/

/-! ### Level 0: Reals (`CD R 0`) — commutative, associative, trivial conjugation -/

theorem cd0_comm {R : Type} [CommRing R] (x y : CD R 0) :
    cdMul x y = cdMul y x := by dsimp only [cdMul]; ring0

theorem cd0_assoc {R : Type} [CommRing R] (x y z : CD R 0) :
    cdMul (cdMul x y) z = cdMul x (cdMul y z) := by dsimp only [cdMul]; ring0

theorem cd0_normSq_mul {R : Type} [CommRing R] (x y : CD R 0) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by dsimp only [cdNormSq, cdMul]; ring0

/-! ### Level 1: Complex (`CD R 1`) — conjugation becomes non-trivial; still commutative, associative, normed -/

def cI {R : Type} [CommRing R] : CD R 1 := (0, 1)

theorem cd1_conj_nontrivial : cdConj (cI : CD Int 1) ≠ cI := by
  intro h
  have h2 : (-1 : Int) = 1 := (Prod.mk.inj h).2
  exact Int.noConfusion h2

theorem cd1_comm {R : Type} [CommRing R] (x y : CD R 1) :
    cdMul x y = cdMul y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  dsimp only [cdMul, cdConj, cdSub, cdAdd]
  exact Prod.ext (by ring0) (by ring0)

theorem cd1_assoc {R : Type} [CommRing R] (x y z : CD R 1) :
    cdMul (cdMul x y) z = cdMul x (cdMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  dsimp only [cdMul, cdConj, cdSub, cdAdd]
  exact Prod.ext (by ring0) (by ring0)

theorem cd1_normSq_mul {R : Type} [CommRing R] (x y : CD R 1) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  dsimp only [cdNormSq, cdMul, cdConj, cdSub, cdAdd]; ring0

/-! ### Level 2: Quaternions (`CD R 2`) — commutativity BREAKS; associative & normed (Euler 4-square) -/

def q1 {R : Type} [CommRing R] : CD R 2 := ((1, 0), (0, 0))
def qI {R : Type} [CommRing R] : CD R 2 := ((0, 1), (0, 0))
def qJ {R : Type} [CommRing R] : CD R 2 := ((0, 0), (1, 0))
def qK {R : Type} [CommRing R] : CD R 2 := ((0, 0), (0, 1))

theorem qI_mul_qJ {R : Type} [CommRing R] : cdMul (qI : CD R 2) qJ = qK := by
  dsimp only [qI, qJ, qK, cdMul, cdConj, cdNeg, cdSub, cdAdd]
  exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))

theorem qJ_mul_qI {R : Type} [CommRing R] : cdMul (qJ : CD R 2) qI = cdNeg qK := by
  dsimp only [qI, qJ, qK, cdMul, cdConj, cdNeg, cdSub, cdAdd]
  exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))

/-- Commutativity breaks strictly at Level 2 (Quaternions): `i*j = k ≠ -k = j*i`. -/
theorem cd2_not_comm : cdMul (qI : CD Int 2) qJ ≠ cdMul qJ qI := by
  intro h
  have h2 := congrArg (fun p => p.2.2) h
  exact Int.noConfusion h2

theorem cd2_assoc {R : Type} [CommRing R] (x y z : CD R 2) :
    cdMul (cdMul x y) z = cdMul x (cdMul y z) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  dsimp only [cdMul, cdConj, cdNeg, cdSub, cdAdd]
  exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))

/-- **Hopf Reference-Frame Invariance (Concrete Abstraction):**
    For any two quaternionic configurations `p, q : CD R 2` and any unit change
    of reference `r` (`‖r‖² = 1`), their relative configuration survives intact:
    `(pr) · \overline{(qr)} = p · q̄`. -/
theorem hopf_relative_invariant {R : Type} [CommRing R] (p q r : CD R 2)
    (hr : cdNormSq r = 1) :
    cdMul (cdMul p r) (cdConj (cdMul q r)) = cdMul p (cdConj q) := by
  rw [cdConj_mul, cd2_assoc, ← cd2_assoc r, (cd_mul_conj_self r).1, hr,
      cdScale_one, cdMul_one_left]

/-- Euler's 4-square identity over any commutative ring `R`. -/
theorem cd2_normSq_mul {R : Type} [CommRing R] (x y : CD R 2) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  dsimp only [cdNormSq, cdMul, cdConj, cdNeg, cdSub, cdAdd]; ring0

/-! ### Level 3: Octonions (`CD R 3`) — associativity BREAKS; alternative & normed (Degen 8-square) -/

def o0 {R : Type} [CommRing R] : CD R 3 := (q1, cdZero)
def o1 {R : Type} [CommRing R] : CD R 3 := (qI, cdZero)
def o2 {R : Type} [CommRing R] : CD R 3 := (qJ, cdZero)
def o3 {R : Type} [CommRing R] : CD R 3 := (qK, cdZero)
def o4 {R : Type} [CommRing R] : CD R 3 := (cdZero, q1)
def o5 {R : Type} [CommRing R] : CD R 3 := (cdZero, qI)
def o6 {R : Type} [CommRing R] : CD R 3 := (cdZero, qJ)
def o7 {R : Type} [CommRing R] : CD R 3 := (cdZero, qK)

/-- Associativity breaks strictly at Level 3 (Octonions): `(o1 * o2) * o4 ≠ o1 * (o2 * o4)`. -/
theorem cd3_not_assoc :
    cdMul (cdMul (o1 : CD Int 3) o2) o4 ≠ cdMul o1 (cdMul o2 o4) := by
  intro h
  have h2 := congrArg (fun p => p.2.2.2) h
  exact Int.noConfusion h2

private theorem cdScale_zero_right {R : Type} [CommRing R] (s : R) : {n : Nat} →
    cdScale s (cdZero : CD R n) = cdZero
  | 0     => by dsimp only [cdScale, cdZero]; ring0
  | _ + 1 => Prod.ext (cdScale_zero_right s) (cdScale_zero_right s)

private theorem cdAdd_cancel_left {R : Type} [CommRing R] {n : Nat} {a b c : CD R n}
    (h : cdAdd a b = cdAdd a c) : b = c := by
  have h1 := congrArg (cdAdd (cdNeg a)) h
  rw [← cdAdd_assoc, ← cdAdd_assoc, cdAdd_comm (cdNeg a) a, cdAdd_neg_cancel,
      cdAdd_zero_left, cdAdd_zero_left] at h1
  exact h1

private theorem cdAdd_cancel_right {R : Type} [CommRing R] {n : Nat} {a b c : CD R n}
    (h : cdAdd b a = cdAdd c a) : b = c := by
  rw [cdAdd_comm b a, cdAdd_comm c a] at h
  exact cdAdd_cancel_left h

private theorem cd_add_conj_eq_two_re {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdAdd x (cdConj x) = cdScale (2 * cdRe x) cdOne
  | 0, x => by dsimp only [cdAdd, cdConj, cdScale, cdRe, cdOne]; ring0
  | _ + 1, (a, b) => by
      dsimp only [cdAdd, cdConj, cdScale, cdRe, cdOne]
      exact Prod.ext (cd_add_conj_eq_two_re a) (by rw [cdAdd_neg_cancel, cdScale_zero_right])

private theorem cdDot_scale_right {R : Type} [CommRing R] (s : R) : {n : Nat} → (x y : CD R n) →
    cdDot x (cdScale s y) = s * cdDot x y
  | 0, x, y => by dsimp only [cdDot, cdScale]; ring0
  | _ + 1, (a, b), (c, d) => by
      dsimp only [cdDot, cdScale]
      rw [cdDot_scale_right s a c, cdDot_scale_right s b d]; ring0

/-- Octonion conjugate-left recovery: `x̄(xy) = ‖x‖² y` (derived structurally from `cd2_assoc`). -/
theorem cd3_conj_mul_left {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdConj x) (cdMul x y) = cdScale (cdNormSq x) y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (cdSub (cdMul (cdConj a) (cdSub (cdMul a c) (cdMul (cdConj d) b)))
                (cdMul (cdConj (cdAdd (cdMul d a) (cdMul b (cdConj c)))) (cdNeg b)),
          cdAdd (cdMul (cdAdd (cdMul d a) (cdMul b (cdConj c))) (cdConj a))
                (cdMul (cdNeg b) (cdConj (cdSub (cdMul a c) (cdMul (cdConj d) b))))) =
         (cdScale (cdNormSq a + cdNormSq b) c, cdScale (cdNormSq a + cdNormSq b) d)
  apply Prod.ext <;> dsimp only
  · rw [cdMul_sub_right, ← cd2_assoc, (cd_mul_conj_self a).2, cdMul_scale_left, cdMul_one_left,
        ← cd2_assoc, cdConj_add, cdConj_mul, cdConj_mul, cdConj_involutive,
        cdMul_add_left, cdMul_neg_right, cdMul_neg_right,
        cd2_assoc c (cdConj b) b, (cd_mul_conj_self b).2, cdMul_scale_right, cdMul_one_right,
        cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add, cdNeg_neg, cdNeg_neg,
        cdAdd_assoc (cdScale (cdNormSq a) c),
        ← cdAdd_assoc (cdNeg (cdMul (cdMul (cdConj a) (cdConj d)) b)),
        cdAdd_comm (cdNeg (cdMul (cdMul (cdConj a) (cdConj d)) b)),
        cdAdd_neg_cancel, cdAdd_zero_left, cdScale_add_left]
  · rw [cdMul_add_left, cd2_assoc d a (cdConj a), (cd_mul_conj_self a).1,
        cdMul_scale_right, cdMul_one_right,
        cdConj_sub, cdConj_mul, cdConj_mul, cdConj_involutive,
        cdMul_sub_right, cdMul_neg_left, cdMul_neg_left,
        ← cd2_assoc b (cdConj c) (cdConj a), ← cd2_assoc b (cdConj b) d,
        (cd_mul_conj_self b).1, cdMul_scale_left, cdMul_one_left,
        cdSub_eq_add_neg, cdNeg_neg,
        cdAdd_assoc (cdScale (cdNormSq a) d),
        ← cdAdd_assoc (cdMul (cdMul b (cdConj c)) (cdConj a)),
        cdAdd_neg_cancel, cdAdd_zero_left, cdScale_add_left]

/-- Octonion left-conjugate recovery: `x(x̄y) = ‖x‖² y`. -/
theorem cd3_mul_conj_left {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul x (cdMul (cdConj x) y) = cdScale (cdNormSq x) y := by
  have h := cd3_conj_mul_left (cdConj x) y
  rw [cdConj_involutive, cdNormSq_conj] at h
  exact h

/-- Octonion right-conjugate recovery: `(yx)x̄ = ‖x‖² y`. -/
theorem cd3_mul_conj_right {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul y x) (cdConj x) = cdScale (cdNormSq x) y := by
  have h := cd3_conj_mul_left (cdConj x) (cdConj y)
  have hc := congrArg cdConj h
  rw [cdConj_mul, cdConj_mul, cdConj_involutive, cdConj_involutive,
      cdConj_scale, cdConj_involutive, cdNormSq_conj] at hc
  exact hc

/-- Octonion conjugate-right recovery: `(yx̄)x = ‖x‖² y`. -/
theorem cd3_conj_mul_right {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul y (cdConj x)) x = cdScale (cdNormSq x) y := by
  have h := cd3_mul_conj_right (cdConj x) y
  rw [cdConj_involutive, cdNormSq_conj] at h
  exact h

/-- Degen's 8-square identity over any commutative ring `R` (3-line structural proof). -/
theorem cd3_normSq_mul {R : Type} [CommRing R] (x y : CD R 3) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by
  rw [← cdDot_self, cd_two_reference_consistent_all.1, cd3_conj_mul_left,
      cdDot_scale_right, cdDot_self]

/-- Left alternativity of the octonions: `x(xy) = (xx)y`. -/
theorem cd3_left_alt {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul x (cdMul x y) = cdMul (cdMul x x) y := by
  have h1 : cdAdd (cdMul x (cdMul x y)) (cdMul (cdConj x) (cdMul x y)) =
      cdScale (2 * cdRe x) (cdMul x y) := by
    rw [← cdMul_add_left, cd_add_conj_eq_two_re, cdMul_scale_left, cdMul_one_left]
  have h2 : cdAdd (cdMul (cdMul x x) y) (cdMul (cdMul (cdConj x) x) y) =
      cdScale (2 * cdRe x) (cdMul x y) := by
    rw [← cdMul_add_left, ← cdMul_add_left, cd_add_conj_eq_two_re,
        cdMul_scale_left, cdMul_one_left, cdMul_scale_left]
  rw [cd3_conj_mul_left] at h1
  rw [(cd_mul_conj_self x).2, cdMul_scale_left, cdMul_one_left] at h2
  exact cdAdd_cancel_right (h1.trans h2.symm)

/-- Right alternativity of the octonions: `(yx)x = y(xx)`. -/
theorem cd3_right_alt {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul y x) x = cdMul y (cdMul x x) := by
  have h := congrArg cdConj (cd3_left_alt (cdConj x) (cdConj y))
  rw [cdConj_mul, cdConj_mul, cdConj_mul, cdConj_mul,
      cdConj_involutive, cdConj_involutive] at h
  exact h

/-- Flexibility of the octonions: `(xy)x = x(yx)`. -/
theorem cd3_flexible {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul x y) x = cdMul x (cdMul y x) := by
  have h := cd3_left_alt (cdAdd x y) x
  rw [cdMul_add_left x y (cdMul (cdAdd x y) x),
      cdMul_add_left x y x, cdMul_add_right x, cdMul_add_right y,
      cdMul_add_left x y (cdAdd x y), cdMul_add_right x x y, cdMul_add_right y x y,
      cdMul_add_left, cdMul_add_left, cdMul_add_left,
      cd3_left_alt x x, cd3_right_alt x y] at h
  have hrearrL :
      cdAdd (cdAdd (cdMul (cdMul x x) x) (cdMul x (cdMul y x)))
            (cdAdd (cdMul y (cdMul x x)) (cdMul y (cdMul y x))) =
      cdAdd (cdAdd (cdMul (cdMul x x) x) (cdMul y (cdMul y x)))
            (cdAdd (cdMul x (cdMul y x)) (cdMul y (cdMul x x))) := by
    rw [cdAdd_comm (cdMul y (cdMul x x)) (cdMul y (cdMul y x)), cdAdd_four_swap]
  have hrearrR :
      cdAdd (cdAdd (cdMul (cdMul x x) x) (cdMul (cdMul x y) x))
            (cdAdd (cdMul y (cdMul x x)) (cdMul (cdMul y y) x)) =
      cdAdd (cdAdd (cdMul (cdMul x x) x) (cdMul (cdMul y y) x))
            (cdAdd (cdMul (cdMul x y) x) (cdMul y (cdMul x x))) := by
    rw [cdAdd_comm (cdMul y (cdMul x x)) (cdMul (cdMul y y) x), cdAdd_four_swap]
  rw [hrearrL, hrearrR, ← cd3_left_alt y x] at h
  have h' := cdAdd_cancel_left h
  exact (cdAdd_cancel_right h').symm

/-! ### Level 4: Sedenions (`CD R 4`) — norm preservation BREAKS and zero divisors appear -/

/-- Canonical sedenion zero-divisor probe `A = (o1, o2)` (`‖A‖² = 2`). -/
def sedWitnessA {R : Type} [CommRing R] : CD R 4 := (o1, o2)

/-- Canonical sedenion blind state `X = (o4, -o7)` (`‖X‖² = 2`). -/
def sedWitnessX {R : Type} [CommRing R] : CD R 4 := (o4, cdNeg o7)

theorem sedWitness_mul_zero {R : Type} [CommRing R] :
    cdMul (sedWitnessA : CD R 4) sedWitnessX = cdZero := by
  dsimp only [sedWitnessA, sedWitnessX, o1, o2, o4, o7, q1, qI, qJ, qK,
              cdMul, cdConj, cdNeg, cdSub, cdAdd, cdZero]
  refine Prod.ext
    (Prod.ext (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))
              (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))))
    (Prod.ext (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))
              (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))))

theorem sedWitness_norms {R : Type} [CommRing R] :
    cdNormSq (sedWitnessA : CD R 4) = 2 ∧ cdNormSq (sedWitnessX : CD R 4) = 2 := by
  dsimp only [sedWitnessA, sedWitnessX, o1, o2, o4, o7, q1, qI, qJ, qK,
              cdNormSq, cdNeg, cdZero]
  exact ⟨by ring0, by ring0⟩

/-! ## 6. The Exact Hurwitz Dichotomy Across All `n : Nat` (Over `Int`) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x :=
  int_sq_nonneg_0 x

theorem cdNormSq_nonneg_int : {n : Nat} → (x : CD Int n) → 0 ≤ cdNormSq x
  | 0, x => int_sq_nonneg x
  | _ + 1, (a, b) => int_add_nonneg_0 (cdNormSq_nonneg_int a) (cdNormSq_nonneg_int b)

theorem cdNormSq_eq_zero_iff_int : {n : Nat} → (x : CD Int n) →
    cdNormSq x = 0 ↔ x = cdZero
  | 0, x =>
      ⟨fun h => int_sq_eq_zero h, fun h => by rw [h]; rfl⟩
  | _ + 1, (a, b) => by
      have ha := cdNormSq_nonneg_int a
      have hb := cdNormSq_nonneg_int b
      constructor
      · intro h
        have ⟨ha0, hb0⟩ := int_add_nonneg_eq_zero ha hb h
        exact Prod.ext ((cdNormSq_eq_zero_iff_int a).mp ha0) ((cdNormSq_eq_zero_iff_int b).mp hb0)
      · intro h
        have ⟨ha0, hb0⟩ := Prod.mk.inj h
        dsimp only [cdNormSq]
        rw [(cdNormSq_eq_zero_iff_int a).mpr ha0, (cdNormSq_eq_zero_iff_int b).mpr hb0]
        rfl

/-- Every level `n ≥ 4` inherits nonzero zero divisors via subalgebra embedding. -/
theorem cd_has_zero_divisors_ge4 (n : Nat) (hn : 4 ≤ n) :
    ∃ A X : CD Int n, A ≠ cdZero ∧ X ≠ cdZero ∧ cdMul A X = cdZero := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 + k := ⟨n - 4, by rw [Nat.add_comm]; exact (nat_sub_add_cancel hn).symm⟩
  refine ⟨cdEmbedUp k sedWitnessA, cdEmbedUp k sedWitnessX, ?_, ?_, ?_⟩
  · intro h
    have hnorm : cdNormSq (cdEmbedUp k (sedWitnessA : CD Int 4)) = 0 := by
      rw [h, cdNormSq_zero]
    rw [cdEmbedUp_normSq, sedWitness_norms.1] at hnorm
    exact Nat.noConfusion (Int.ofNat.inj hnorm)
  · intro h
    have hnorm : cdNormSq (cdEmbedUp k (sedWitnessX : CD Int 4)) = 0 := by
      rw [h, cdNormSq_zero]
    rw [cdEmbedUp_normSq, sedWitness_norms.2] at hnorm
    exact Nat.noConfusion (Int.ofNat.inj hnorm)
  · rw [← cdEmbedUp_mul, sedWitness_mul_zero, cdEmbedUp_zero]

/-- **Hurwitz Dichotomy (Norm Preservation):**
    Across the entire infinite Cayley–Dickson tower `CD Int n`, multiplication
    preserves squared norm (`‖xy‖² = ‖x‖²‖y‖²`) **if and only if** `n ≤ 3`
    (dimensions `1, 2, 4, 8`: Reals, Complex, Quaternions, Octonions). -/
theorem hurwitz_cd_norm_dichotomy (n : Nat) :
    (∀ x y : CD Int n, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ↔ n ≤ 3 := by
  constructor
  · intro hnorm
    match nat_lt_or_ge 3 n with
    | Or.inr hle => exact hle
    | Or.inl hlt =>
        obtain ⟨A, X, hA, hX, hAX⟩ := cd_has_zero_divisors_ge4 n hlt
        have hmul := hnorm A X
        rw [hAX, cdNormSq_zero] at hmul
        cases int_mul_eq_zero hmul.symm with
        | inl h0 => exact False.elim (hA ((cdNormSq_eq_zero_iff_int A).mp h0))
        | inr h0 => exact False.elim (hX ((cdNormSq_eq_zero_iff_int X).mp h0))
  · intro hle
    cases n with
    | zero => exact cd0_normSq_mul
    | succ n1 =>
        cases n1 with
        | zero => exact cd1_normSq_mul
        | succ n2 =>
            cases n2 with
            | zero => exact cd2_normSq_mul
            | succ n3 =>
                cases n3 with
                | zero => exact cd3_normSq_mul
                | succ _ =>
                    exact False.elim (Nat.not_lt_zero _
                      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle))))

/-- **Hurwitz Dichotomy (No Zero Divisors):**
    Across the entire infinite Cayley–Dickson tower `CD Int n`, multiplication
    is free of zero divisors (`xy = 0 → x = 0 ∨ y = 0`) **if and only if** `n ≤ 3`. -/
theorem hurwitz_cd_no_zero_divisors_dichotomy (n : Nat) :
    (∀ x y : CD Int n, cdMul x y = cdZero → x = cdZero ∨ y = cdZero) ↔ n ≤ 3 := by
  constructor
  · intro hnozd
    match nat_lt_or_ge 3 n with
    | Or.inr hle => exact hle
    | Or.inl hlt =>
        obtain ⟨A, X, hA, hX, hAX⟩ := cd_has_zero_divisors_ge4 n hlt
        cases hnozd A X hAX with
        | inl h => exact False.elim (hA h)
        | inr h => exact False.elim (hX h)
  · intro hle x y hxy
    have hnorm := (hurwitz_cd_norm_dichotomy n).mpr hle x y
    rw [hxy, cdNormSq_zero] at hnorm
    cases int_mul_eq_zero hnorm.symm with
    | inl h0 => exact Or.inl ((cdNormSq_eq_zero_iff_int x).mp h0)
    | inr h0 => exact Or.inr ((cdNormSq_eq_zero_iff_int y).mp h0)

/-! ## 5. Moufang `Spin(8)` Triality at `8D` & Qualitative Closure at `16D` -/

/-- **Bridge from Layer 2 (`QuarterTurn` → `CD R 1`):**
    Level `1` of the inductive Cayley–Dickson tower `CD R 1` IS literally `QuarterTurn.Pair R`:
    its multiplication is `complexMul`, left-multiplying by `(0, 1)` IS the quarter-turn `J`,
    and its inner product and squared norm match `pairDot` and `pairNormSq` identically. -/
theorem cd1_eq_quarterTurn {R : Type} [CommRing R] (u v : CD R 1) :
    cdMul (n := 1) u v = IdentityGenerator.QuarterTurn.complexMul u v ∧
    cdMul (n := 1) (0, 1) v = IdentityGenerator.QuarterTurn.J v ∧
    cdDot (n := 1) u v = IdentityGenerator.QuarterTurn.pairDot u v ∧
    cdNormSq (n := 1) v = IdentityGenerator.QuarterTurn.pairNormSq v := by
  rcases u with ⟨u0, u1⟩
  rcases v with ⟨v0, v1⟩
  dsimp only [cdMul, cdConj, cdAdd, cdSub, cdDot, cdNormSq,
              IdentityGenerator.QuarterTurn.complexMul,
              IdentityGenerator.QuarterTurn.J,
              IdentityGenerator.QuarterTurn.pairDot,
              IdentityGenerator.QuarterTurn.pairNormSq]
  exact ⟨Prod.ext (by ring0) (by ring0), Prod.ext (by ring0) (by ring0), by ring0, by ring0⟩

private def assoc3 {R : Type} [CommRing R] (x y z : CD R 3) : CD R 3 :=
  cdSub (cdMul (cdMul x y) z) (cdMul x (cdMul y z))

private theorem assoc3_sub_cancel {R : Type} [CommRing R] {a b : CD R 3}
    (h : cdSub a b = cdZero) : a = b := by
  rw [cdSub_eq_add_neg] at h
  have h1 := congrArg (fun u => cdAdd u b) h
  rw [cdAdd_assoc, cdAdd_comm (cdNeg b) b, cdAdd_neg_cancel, cdAdd_zero_right, cdAdd_zero_left] at h1
  exact h1

private theorem assoc3_add_left {R : Type} [CommRing R] (x₁ x₂ y z : CD R 3) :
    assoc3 (cdAdd x₁ x₂) y z = cdAdd (assoc3 x₁ y z) (assoc3 x₂ y z) := by
  dsimp only [assoc3]
  rw [cdMul_add_left, cdMul_add_left, cdMul_add_left,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add]
  exact cdAdd_four_swap _ _ _ _

private theorem assoc3_add_mid {R : Type} [CommRing R] (x y₁ y₂ z : CD R 3) :
    assoc3 x (cdAdd y₁ y₂) z = cdAdd (assoc3 x y₁ z) (assoc3 x y₂ z) := by
  dsimp only [assoc3]
  rw [cdMul_add_right, cdMul_add_left, cdMul_add_left, cdMul_add_right,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add]
  exact cdAdd_four_swap _ _ _ _

private theorem assoc3_add_right {R : Type} [CommRing R] (x y z₁ z₂ : CD R 3) :
    assoc3 x y (cdAdd z₁ z₂) = cdAdd (assoc3 x y z₁) (assoc3 x y z₂) := by
  dsimp only [assoc3]
  rw [cdMul_add_right, cdMul_add_right, cdMul_add_right,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add]
  exact cdAdd_four_swap _ _ _ _

private theorem assoc3_sub_left {R : Type} [CommRing R] (x₁ x₂ y z : CD R 3) :
    assoc3 (cdSub x₁ x₂) y z = cdSub (assoc3 x₁ y z) (assoc3 x₂ y z) := by
  dsimp only [assoc3]
  rw [cdMul_sub_left, cdMul_sub_left, cdMul_sub_left,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add, cdNeg_neg, cdNeg_add, cdNeg_neg]
  exact cdAdd_four_swap _ _ _ _

private theorem assoc3_scale_left {R : Type} [CommRing R] (s : R) (x y z : CD R 3) :
    assoc3 (cdScale s x) y z = cdScale s (assoc3 x y z) := by
  dsimp only [assoc3]
  rw [cdMul_scale_left, cdMul_scale_left, cdMul_scale_left,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdScale_add_right, cdScale_neg]

private theorem assoc3_one_left {R : Type} [CommRing R] (y z : CD R 3) :
    assoc3 cdOne y z = cdZero := by
  dsimp only [assoc3]; rw [cdMul_one_left, cdMul_one_left, cdSub_self]

private theorem assoc3_eq_zero_xx {R : Type} [CommRing R] (x z : CD R 3) :
    assoc3 x x z = cdZero := by
  dsimp only [assoc3]; rw [cd3_left_alt, cdSub_self]

private theorem assoc3_eq_zero_yy {R : Type} [CommRing R] (x y : CD R 3) :
    assoc3 x y y = cdZero := by
  dsimp only [assoc3]; rw [cd3_right_alt, cdSub_self]

private theorem assoc3_skew_12 {R : Type} [CommRing R] (x y z : CD R 3) :
    assoc3 y x z = cdNeg (assoc3 x y z) := by
  have h := assoc3_eq_zero_xx (cdAdd x y) z
  rw [assoc3_add_left, assoc3_add_mid, assoc3_add_mid,
      assoc3_eq_zero_xx x z, assoc3_eq_zero_xx y z,
      cdAdd_zero_left, cdAdd_zero_right] at h
  have h1 := congrArg (cdAdd (cdNeg (assoc3 x y z))) h
  rw [← cdAdd_assoc, cdAdd_comm (cdNeg _) (assoc3 x y z), cdAdd_neg_cancel,
      cdAdd_zero_left, cdAdd_zero_right] at h1
  exact h1

private theorem assoc3_skew_23 {R : Type} [CommRing R] (x y z : CD R 3) :
    assoc3 x z y = cdNeg (assoc3 x y z) := by
  have h := assoc3_eq_zero_yy x (cdAdd y z)
  rw [assoc3_add_mid, assoc3_add_right, assoc3_add_right,
      assoc3_eq_zero_yy x y, assoc3_eq_zero_yy x z,
      cdAdd_zero_left, cdAdd_zero_right] at h
  have h1 := congrArg (cdAdd (cdNeg (assoc3 x y z))) h
  rw [← cdAdd_assoc, cdAdd_comm (cdNeg _) (assoc3 x y z), cdAdd_neg_cancel,
      cdAdd_zero_left, cdAdd_zero_right] at h1
  exact h1

private theorem cd3_teichmuller {R : Type} [CommRing R] (w x y z : CD R 3) :
    cdAdd (cdSub (assoc3 (cdMul w x) y z) (assoc3 w (cdMul x y) z)) (assoc3 w x (cdMul y z)) =
    cdAdd (cdMul w (assoc3 x y z)) (cdMul (assoc3 w x y) z) := by
  dsimp only [assoc3]
  rw [cdMul_sub_right, cdMul_sub_left,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg,
      cdNeg_add, cdNeg_neg]
  -- Cancel -((wx)(yz)) and +((wx)(yz))
  have h1 :
      cdAdd (cdAdd (cdAdd (cdMul (cdMul (cdMul w x) y) z) (cdNeg (cdMul (cdMul w x) (cdMul y z))))
                   (cdAdd (cdNeg (cdMul (cdMul w (cdMul x y)) z)) (cdMul w (cdMul (cdMul x y) z))))
            (cdAdd (cdMul (cdMul w x) (cdMul y z)) (cdNeg (cdMul w (cdMul x (cdMul y z))))) =
      cdAdd (cdAdd (cdMul (cdMul (cdMul w x) y) z) (cdNeg (cdMul (cdMul w (cdMul x y)) z)))
            (cdAdd (cdMul w (cdMul (cdMul x y) z)) (cdNeg (cdMul w (cdMul x (cdMul y z))))) := by
    rw [cdAdd_assoc (cdAdd (cdMul (cdMul (cdMul w x) y) z) (cdNeg (cdMul (cdMul w x) (cdMul y z)))),
        cdAdd_comm (cdAdd (cdNeg (cdMul (cdMul w (cdMul x y)) z)) (cdMul w (cdMul (cdMul x y) z))),
        cdAdd_assoc (cdMul (cdMul w x) (cdMul y z)),
        cdAdd_assoc (cdMul (cdMul (cdMul w x) y) z) (cdNeg (cdMul (cdMul w x) (cdMul y z))),
        ← cdAdd_assoc (cdNeg (cdMul (cdMul w x) (cdMul y z))) (cdMul (cdMul w x) (cdMul y z)),
        cdAdd_comm (cdNeg (cdMul (cdMul w x) (cdMul y z))) (cdMul (cdMul w x) (cdMul y z)),
        cdAdd_neg_cancel, cdAdd_zero_left,
        cdAdd_comm (cdNeg (cdMul w (cdMul x (cdMul y z)))),
        cdAdd_assoc (cdNeg (cdMul (cdMul w (cdMul x y)) z)),
        ← cdAdd_assoc (cdMul (cdMul (cdMul w x) y) z)]
  rw [h1, cdAdd_comm]

private theorem cd3_sq_eq {R : Type} [CommRing R] (x : CD R 3) :
    cdMul x x = cdSub (cdScale (2 * cdRe x) x) (cdScale (cdNormSq x) cdOne) := by
  have h : cdAdd (cdMul x x) (cdMul (cdConj x) x) = cdScale (2 * cdRe x) x := by
    rw [← cdMul_add_left, cd_add_conj_eq_two_re, cdMul_scale_left, cdMul_one_left]
  rw [(cd_mul_conj_self x).2] at h
  have h1 := congrArg (fun u => cdSub u (cdScale (cdNormSq x) cdOne)) h
  rw [cdSub_eq_add_neg, cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right] at h1
  exact h1

private theorem assoc3_x_xy {R : Type} [CommRing R] (x y z : CD R 3) :
    assoc3 x (cdMul x y) z = cdMul (cdConj x) (assoc3 x y z) := by
  have ht := cd3_teichmuller x x y z
  rw [assoc3_eq_zero_xx x (cdMul y z), assoc3_eq_zero_xx x y,
      cdMul_zero_left, cdAdd_zero_right, cdAdd_zero_right,
      cd3_sq_eq x, assoc3_sub_left, assoc3_scale_left, assoc3_scale_left,
      assoc3_one_left, cdScale_zero_right, cdSub_zero_right] at ht
  -- ht : cdSub (cdScale (2 * cdRe x) (assoc3 x y z)) (assoc3 x (cdMul x y) z) = cdMul x (assoc3 x y z)
  have hconj : cdAdd (cdMul x (assoc3 x y z)) (cdMul (cdConj x) (assoc3 x y z)) =
      cdScale (2 * cdRe x) (assoc3 x y z) := by
    rw [← cdMul_add_left, cd_add_conj_eq_two_re, cdMul_scale_left, cdMul_one_left]
  rw [← ht, cdSub_eq_add_neg] at hconj
  have h2 := congrArg (fun u => cdAdd u (assoc3 x (cdMul x y) z)) hconj
  rw [cdAdd_assoc (cdScale (2 * cdRe x) (assoc3 x y z)),
      cdAdd_comm (cdNeg (assoc3 x (cdMul x y) z)),
      cdAdd_assoc (cdScale (2 * cdRe x) (assoc3 x y z)),
      cdAdd_assoc (cdMul (cdConj x) (assoc3 x y z)),
      cdAdd_comm (cdNeg (assoc3 x (cdMul x y) z)),
      cdAdd_neg_cancel, cdAdd_zero_right] at h2
  exact (cdAdd_cancel_left h2).symm

/-- **Left Moufang Triality Identity on Octonions (`CD R 3`):**
    `x (y (x z)) = ((x y) x) z`. -/
theorem cd3_moufang_left {R : Type} [CommRing R] (x y z : CD R 3) :
    cdMul x (cdMul y (cdMul x z)) = cdMul (cdMul (cdMul x y) x) z := by
  symm
  apply assoc3_sub_cancel
  have hsplit : cdSub (cdMul (cdMul (cdMul x y) x) z) (cdMul x (cdMul y (cdMul x z))) =
      cdAdd (assoc3 (cdMul x y) x z) (assoc3 x y (cdMul x z)) := by
    dsimp only [assoc3]
    rw [cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg,
        cdAdd_assoc, ← cdAdd_assoc (cdNeg (cdMul (cdMul x y) (cdMul x z))),
        cdAdd_comm (cdNeg (cdMul (cdMul x y) (cdMul x z))),
        cdAdd_neg_cancel, cdAdd_zero_left]
  rw [hsplit, assoc3_skew_12 x (cdMul x y) z, assoc3_x_xy x y z,
      assoc3_skew_23 x (cdMul x z) y, assoc3_x_xy x z y,
      assoc3_skew_23 x y z, cdMul_neg_right, cdNeg_neg,
      cdAdd_comm (cdNeg _), cdAdd_neg_cancel]

/-- **Right Moufang Triality Identity on Octonions (`CD R 3`):**
    `((x y) z) y = x (y (z y))`. -/
theorem cd3_moufang_right {R : Type} [CommRing R] (x y z : CD R 3) :
    cdMul (cdMul (cdMul x y) z) y = cdMul x (cdMul y (cdMul z y)) := by
  have h := congrArg cdConj (cd3_moufang_left (cdConj y) (cdConj z) (cdConj x))
  rw [cdConj_mul, cdConj_mul, cdConj_mul, cdConj_mul, cdConj_mul, cdConj_mul,
      cdConj_involutive, cdConj_involutive, cdConj_involutive] at h
  exact h

/-- **Middle Moufang Triality Identity on Octonions (`CD R 3`):**
    `(x y)(z x) = x ((y z) x)` — generating `Spin(8)` triality (`8_v × 8_+ → 8_-`). -/
theorem cd3_moufang_middle {R : Type} [CommRing R] (x y z : CD R 3) :
    cdMul (cdMul x y) (cdMul z x) = cdMul x (cdMul (cdMul y z) x) := by
  have hdot_one : ∀ {m : Nat} (u : CD R m), cdDot cdOne u = cdRe u := by
    intro m; induction m with
    | zero => intro u; dsimp only [cdDot, cdOne, cdRe]; ring0
    | succ m ih =>
        intro (a, b)
        have hdot0 : ∀ {k : Nat} (v : CD R k), cdDot cdZero v = 0 := by
          intro k; induction k with
          | zero => intro v; dsimp only [cdDot, cdZero]; ring0
          | succ k ihk => intro (p, q); dsimp only [cdDot, cdZero]; rw [ihk p, ihk q]; ring0
        dsimp only [cdDot, cdOne, cdRe]; rw [ih a, hdot0 b]; ring0
  have hre_sub : ∀ {m : Nat} (u v : CD R m), cdRe (cdSub u v) = cdRe u - cdRe v := by
    intro m; induction m with
    | zero => intro u v; rfl
    | succ m ih => intro (a, _) (c, _); exact ih a c
  have hre_add : ∀ {m : Nat} (u v : CD R m), cdRe (cdAdd u v) = cdRe u + cdRe v := by
    intro m; induction m with
    | zero => intro u v; rfl
    | succ m ih => intro (a, _) (c, _); exact ih a c
  have hnorm_add : ∀ {m : Nat} (u v : CD R m),
      cdNormSq (cdAdd u v) = cdNormSq u + 2 * cdDot u v + cdNormSq v := by
    intro m; induction m with
    | zero => intro u v; dsimp only [cdNormSq, cdAdd, cdDot]; ring0
    | succ m ih =>
        intro (a, b) (c, d)
        dsimp only [cdNormSq, cdAdd, cdDot]; rw [ih a c, ih b d]; ring0
  have hdot_sub_right : ∀ {m : Nat} (u v w : CD R m),
      cdDot u (cdSub v w) = cdDot u v - cdDot u w := by
    intro m; induction m with
    | zero => intro u v w; dsimp only [cdDot, cdSub]; ring0
    | succ m ih => intro (u1, u2) (v1, v2) (w1, w2); dsimp only [cdDot, cdSub]; rw [ih, ih]; ring0
  -- 1. Re(assoc3 x y z) = 0
  have hre_a : cdRe (assoc3 x y z) = 0 := by
    dsimp only [assoc3]
    rw [hre_sub, ← hdot_one, ← hdot_one]
    have heq : cdDot cdOne (cdMul (cdMul x y) z) = cdDot cdOne (cdMul x (cdMul y z)) := by
      rw [cdDot_comm cdOne (cdMul (cdMul x y) z), cd_two_reference_consistent_all.2.1,
          cdMul_one_left, cd_two_reference_consistent_all.2.1, ← cdConj_mul,
          ← cdMul_one_left (cdConj (cdMul y z)), ← cd_two_reference_consistent_all.2.1,
          cdDot_comm]
    rw [heq]; ring0
  -- 2. ⟨x, assoc3 x y z⟩ = 0
  have hdot_xa : cdDot x (assoc3 x y z) = 0 := by
    dsimp only [assoc3]
    rw [hdot_sub_right]
    have heq : cdDot x (cdMul (cdMul x y) z) = cdDot x (cdMul x (cdMul y z)) := by
      rw [cdDot_comm x (cdMul (cdMul x y) z), cd_two_reference_consistent_all.2.1,
          cd_two_reference_consistent_all.1, cd3_conj_mul_left, cdDot_scale_right,
          cdDot_comm x (cdMul x (cdMul y z)), cd_two_reference_consistent_all.1,
          (cd_mul_conj_self x).2, cdDot_scale_right, cd_two_reference_consistent_all.2.1,
          cdMul_one_left]
    rw [heq]; ring0
  -- 3. Polarized quadratic identity: u*v + v*u = (2 Re u) v + (2 Re v) u - (2 ⟨u,v⟩) · 1
  have hanticomm : cdAdd (cdMul x (assoc3 x y z)) (cdMul (assoc3 x y z) x) =
      cdScale (2 * cdRe x) (assoc3 x y z) := by
    let v := assoc3 x y z
    have hsum := cd3_sq_eq (cdAdd x v)
    rw [cdMul_add_left, cdMul_add_right, cdMul_add_right,
        cd3_sq_eq x, cd3_sq_eq v,
        hre_add, hnorm_add, hre_a, hdot_xa] at hsum
    have hsc1 : 2 * (cdRe x + 0) = 2 * cdRe x := by ring0
    have hsc2 : 2 * (0 : R) = 0 := by ring0
    have hsc3 : cdNormSq x + 0 + cdNormSq v = cdNormSq x + cdNormSq v := by ring0
    rw [hsc1, hsc2, hsc3, cdScale_zero, cdScale_add_right, cdScale_add_left] at hsum
    have hrearrL :
        cdAdd (cdAdd (cdSub (cdScale (2 * cdRe x) x) (cdScale (cdNormSq x) cdOne)) (cdMul x v))
              (cdAdd (cdMul v x) (cdSub cdZero (cdScale (cdNormSq v) cdOne))) =
        cdAdd (cdSub (cdScale (2 * cdRe x) x) (cdAdd (cdScale (cdNormSq x) cdOne) (cdScale (cdNormSq v) cdOne)))
              (cdAdd (cdMul x v) (cdMul v x)) := by
      rw [cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdAdd_zero_left, cdNeg_add,
          cdAdd_comm (cdMul v x) (cdNeg (cdScale (cdNormSq v) cdOne)),
          cdAdd_four_swap, cdAdd_assoc (cdScale (2 * cdRe x) x)]
    have hrearrR :
        cdSub (cdAdd (cdScale (2 * cdRe x) x) (cdScale (2 * cdRe x) v))
              (cdAdd (cdScale (cdNormSq x) cdOne) (cdScale (cdNormSq v) cdOne)) =
        cdAdd (cdSub (cdScale (2 * cdRe x) x) (cdAdd (cdScale (cdNormSq x) cdOne) (cdScale (cdNormSq v) cdOne)))
              (cdScale (2 * cdRe x) v) := by
      rw [cdSub_eq_add_neg, cdSub_eq_add_neg, cdAdd_assoc,
          cdAdd_comm (cdScale (2 * cdRe x) v), ← cdAdd_assoc]
    rw [hrearrL, hrearrR] at hsum
    exact cdAdd_cancel_left hsum
  -- 4. Therefore assoc3 x y z * x = x̄ * assoc3 x y z
  have hax_eq : cdMul (assoc3 x y z) x = cdMul (cdConj x) (assoc3 x y z) := by
    have hconj : cdAdd (cdMul x (assoc3 x y z)) (cdMul (cdConj x) (assoc3 x y z)) =
        cdScale (2 * cdRe x) (assoc3 x y z) := by
      rw [← cdMul_add_left, cd_add_conj_eq_two_re, cdMul_scale_left, cdMul_one_left]
    exact cdAdd_cancel_left (hanticomm.trans hconj.symm)
  -- 5. Hence assoc3 (x*y) z x = assoc3 x y z * x, giving (xy)(zx) = (x(yz))x = x((yz)x)
  have hkey : assoc3 (cdMul x y) z x = cdMul (assoc3 x y z) x := by
    rw [assoc3_skew_23 (cdMul x y) x z, assoc3_skew_12 x (cdMul x y) z, cdNeg_neg,
        assoc3_x_xy x y z, ← hax_eq]
  dsimp only [assoc3] at hkey
  rw [cdMul_sub_left, cdSub_eq_add_neg, cdSub_eq_add_neg] at hkey
  have hneg := cdAdd_cancel_left hkey
  have hpos := congrArg cdNeg hneg
  rw [cdNeg_neg, cdNeg_neg] at hpos
  rw [hpos, cd3_flexible]

/-- **Qualitative Closure of the Infinite Cayley–Dickson Tower at `16D` (`n = 4`):**
    For EVERY `n ≥ 4`, `CD Int n` is simultaneously non-commutative, non-associative,
    non-norm-preserving, and possesses nonzero zero divisors — no qualitatively new
    algebraic property breaks above `16D`. -/
theorem tower_qualitative_closure (n : Nat) (hn : 4 ≤ n) :
    (∃ a b : CD Int n, cdMul a b ≠ cdMul b a) ∧
    (∃ a b c : CD Int n, cdMul (cdMul a b) c ≠ cdMul a (cdMul b c)) ∧
    (¬ ∀ a b : CD Int n, cdNormSq (cdMul a b) = cdNormSq a * cdNormSq b) ∧
    (∃ a b : CD Int n, a ≠ cdZero ∧ b ≠ cdZero ∧ cdMul a b = cdZero) := by
  refine ⟨?_, ?_, ?_, cd_has_zero_divisors_ge4 n hn⟩
  · have hn2 : 2 ≤ n := Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hn)
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by rw [Nat.add_comm]; exact (nat_sub_add_cancel hn2).symm⟩
    refine ⟨cdEmbedUp k (qI : CD Int 2), cdEmbedUp k (qJ : CD Int 2), fun h => cd2_not_comm ?_⟩
    rw [← cdEmbedUp_mul, ← cdEmbedUp_mul] at h
    exact cdEmbedUp_injective k h
  · have hn3 : 3 ≤ n := Nat.le_trans (Nat.le_succ 3) hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by rw [Nat.add_comm]; exact (nat_sub_add_cancel hn3).symm⟩
    refine ⟨cdEmbedUp k (o1 : CD Int 3), cdEmbedUp k (o2 : CD Int 3), cdEmbedUp k (o4 : CD Int 3),
            fun h => cd3_not_assoc ?_⟩
    rw [← cdEmbedUp_mul, ← cdEmbedUp_mul, ← cdEmbedUp_mul, ← cdEmbedUp_mul] at h
    exact cdEmbedUp_injective k h
  · intro hnorm
    have hle := (hurwitz_cd_norm_dichotomy n).mp hnorm
    exact nat_not_le_of_lt hn hle

end IdentityGenerator.CayleyDickson
