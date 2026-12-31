import IdentityGenerator.IntegerLaws
import IdentityGenerator.HopfAndSedenions
import IdentityGenerator.ConstructiveRing

/-!
# Layer 5 — The `G₂ = Aut(O)` Bijection & Mathematical Projections from the Tower

This module closes the top of the tower and maps concrete branches of
mathematics directly out of the single inductive generator `CD`:

1. **`G₂ = Aut(O)` Bijection ("The zeroes of 16D ARE the symmetries of 8D"):**
   - Every basic octonion triple `(u, v, p)` (unit imaginary, mutually
     orthogonal, `p ⊥ u*v`) satisfies exact anti-associativity
     `(u*p)*v = -u*(p*v)` (proved conceptually in 4 lines via skew-associativity,
     over ANY commutative ring `R`) and yields a canonical 16D sedenion
     zero-divisor pair `A = (u, v)`, `X = (p, (v p̄) u)` with `A * X = 0`.
   - Every basic triple constructs an explicit octonion automorphism
     `frameMap t : CD R 3 → CD R 3` preserving `1, +, *, scale` (proved by
     recovering the exact Cayley–Dickson doubling relations inside `O`).
   - Conversely, every octonion automorphism `φ` over `Int` (or `Rat`)
     automatically preserves `cdRe`, `cdNormSq`, `cdDot`, `cdConj`, maps
     `(o1, o2, o4)` to a `BasicTriple`, and is uniquely determined by it.
   - Chaining the two inverse pairs establishes constructive bijections:
     `UnitZDPair Int ≃ BasicTriple Int ≃ OctonionAut Int` (and over `Rat`).

2. **Concrete Mathematical Projections from the Generator:**
   - **Logic & Bits (`Bool ↪ S⁰ ⊂ CD Int 0`):** `XOR` is multiplication, `NOT` is negation.
   - **Arithmetic (`Nat ↪ Int ↪ Rat ↪ CD Rat n`):** exact subring embedding at every level.
   - **3D Spatial Rotations & Spin Double Cover (`S³ → SO(3)`):** `v ↦ q v q̄` preserves
     3D imaginary space, preserves norm, composes multiplicatively, and identifies `±q`.
   - **Clifford Algebra Seed (`Cl(0, 2) ≅ CD R 2`):** exact anticommutation `qI² = qJ² = -1`,
     `qI qJ + qJ qI = 0`, and unique Clifford basis decomposition.
   - **Universal Finite Group Orthogonal Embedding (Cayley's Theorem into `O(|G|)`):**
     Every finite group `G` (including all 26 sporadics and the 6 Pariahs) embeds
     faithfully as an orthogonal linear representation preserving the Euclidean
     inner product on `G → R`.
-/

namespace IdentityGenerator.G2AndProjections

attribute [local instance 2000] IdentityGenerator.IntegerLaws.ring

open Lean.Grind
open IdentityGenerator.CayleyDickson
open IdentityGenerator.HopfAndSedenions
open IdentityGenerator.ConstructiveRing

/-! ## 1. Conceptual Octonion Algebra Toolkit (Skew-Associator & Anticommutation) -/

private theorem cd_add_conj_eq_two_re0 {R : Type} [CommRing R] :
    {n : Nat} → (x : CD R n) → cdAdd x (cdConj x) = cdScale (2 * cdRe x) cdOne
  | 0, x => by dsimp only [cdAdd, cdConj, cdScale, cdRe, cdOne]; ring0
  | _ + 1, (a, b) => Prod.ext (cd_add_conj_eq_two_re0 a)
      (by change cdAdd b (cdNeg b) = cdScale (2 * cdRe a) cdZero
          rw [cdAdd_neg_cancel, cdScale_cdZero])

private theorem cd_isImag_of_re_zero0 {R : Type} [CommRing R] :
    {n : Nat} → (x : CD R n) → cdRe x = 0 → cdConj x = cdNeg x
  | 0, x, h => by
      dsimp only [cdRe] at h
      dsimp only [cdConj, cdNeg]; rw [h]; ring0
  | _ + 1, (a, _), h => Prod.ext (cd_isImag_of_re_zero0 a h) rfl

private theorem cdDot_zero_left0 {R : Type} [CommRing R] :
    {n : Nat} → (x : CD R n) → cdDot cdZero x = 0
  | 0, x => by dsimp only [cdDot, cdZero]; ring0
  | _ + 1, (a, b) => by
      change cdDot cdZero a + cdDot cdZero b = 0
      rw [cdDot_zero_left0 a, cdDot_zero_left0 b]; ring0

private theorem cdDot_one_left0 {R : Type} [CommRing R] :
    {n : Nat} → (x : CD R n) → cdDot cdOne x = cdRe x
  | 0, x => by dsimp only [cdDot, cdOne, cdRe]; ring0
  | _ + 1, (a, b) => by
      change cdDot cdOne a + cdDot cdZero b = cdRe a
      rw [cdDot_one_left0 a, cdDot_zero_left0 b]; ring0

private theorem cdRe_add0 {R : Type} [CommRing R] :
    {n : Nat} → (a b : CD R n) → cdRe (cdAdd a b) = cdRe a + cdRe b
  | 0, _, _ => rfl
  | _ + 1, (a1, _), (b1, _) => cdRe_add0 a1 b1

private theorem cdRe_neg0 {R : Type} [CommRing R] :
    {n : Nat} → (a : CD R n) → cdRe (cdNeg a) = -cdRe a
  | 0, _ => rfl
  | _ + 1, (a1, _) => cdRe_neg0 a1

private theorem cdNormSq_add_polar0 {R : Type} [CommRing R] :
    {n : Nat} → (a b : CD R n) → cdNormSq (cdAdd a b) = cdNormSq a + cdNormSq b + 2 * cdDot a b
  | 0, a, b => by dsimp only [cdNormSq, cdAdd, cdDot]; ring0
  | _ + 1, (a1, a2), (b1, b2) => by
      change cdNormSq (cdAdd a1 b1) + cdNormSq (cdAdd a2 b2) =
             (cdNormSq a1 + cdNormSq a2) + (cdNormSq b1 + cdNormSq b2) + 2 * (cdDot a1 b1 + cdDot a2 b2)
      rw [cdNormSq_add_polar0 a1 b1, cdNormSq_add_polar0 a2 b2]; ring0

private theorem cdAdd_cancel_left0 {R : Type} [CommRing R] {n : Nat} {k u v : CD R n}
    (h : cdAdd k u = cdAdd k v) : u = v := by
  have h1 := congrArg (fun w => cdAdd (cdNeg k) w) h
  rw [← cdAdd_assoc, ← cdAdd_assoc, cdAdd_comm (cdNeg k) k, cdAdd_neg_cancel,
      cdAdd_zero_left, cdAdd_zero_left] at h1
  exact h1

private theorem cdSub_of_add_eq0 {R : Type} [CommRing R] {n : Nat} {a b c d : CD R n}
    (h : cdAdd a b = cdAdd c d) : cdSub a c = cdSub d b := by
  have h1 := congrArg (fun w => cdAdd w (cdAdd (cdNeg c) (cdNeg b))) h
  rw [cdAdd_four_swap, cdAdd_neg_cancel b, cdAdd_zero_right,
      cdAdd_four_swap, cdAdd_neg_cancel c, cdAdd_zero_left] at h1
  rw [cdSub_eq_add_neg, cdSub_eq_add_neg]
  exact h1

private theorem cd_re_mul_imag_dot0 {R : Type} [CommRing R] {n : Nat} (a b : CD R n)
    (hb : cdRe b = 0) : cdRe (cdMul a b) = -cdDot a b := by
  have hR := (cd_two_reference_consistent_all (R := R) (n := n)).2.1
  rw [← cdDot_one_left0, cdDot_comm, hR a b cdOne, cdMul_one_left,
      cd_isImag_of_re_zero0 b hb, cdDot_neg_right]

/-- Exact quadratic equation satisfied by every octonion `x : CD R 3`:
    `x² = (2 Re x) x - ‖x‖² · 1`. -/
theorem cd3_quadratic {R : Type} [CommRing R] (x : CD R 3) :
    cdMul x x = cdSub (cdScale (2 * cdRe x) x) (cdScale (cdNormSq x) cdOne) := by
  have h := congrArg (cdMul x) (cd_add_conj_eq_two_re0 x)
  rw [cdMul_add_right, (cd_mul_conj_self x).1, cdMul_scale_right, cdMul_one_right] at h
  have h' := congrArg (fun w => cdAdd w (cdNeg (cdScale (cdNormSq x) cdOne))) h
  rw [cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right, ← cdSub_eq_add_neg] at h'
  exact h'

/-- Purely imaginary octonions (`cdRe x = 0`) square to `-‖x‖² · 1`. -/
theorem cd3_imag_sq {R : Type} [CommRing R] (x : CD R 3) (hRe : cdRe x = 0) :
    cdMul x x = cdNeg (cdScale (cdNormSq x) cdOne) := by
  rw [cd3_quadratic x, hRe]
  have h0 : (2 : R) * 0 = 0 := by ring0
  rw [h0, cdScale_zero, cdSub_eq_add_neg, cdAdd_zero_left]

/-- Purely imaginary octonions satisfy `cdIsImag x` (`x̄ = -x`) over ANY ring `R`. -/
theorem cd3_isImag_of_re_zero {R : Type} [CommRing R] (x : CD R 3) (hRe : cdRe x = 0) :
    cdIsImag x :=
  cd_isImag_of_re_zero0 x hRe

/-- Orthogonal purely imaginary octonions anticommute: `a * b = -(b * a)`. -/
theorem cd3_imag_anticomm {R : Type} [CommRing R] (a b : CD R 3)
    (ha : cdRe a = 0) (hb : cdRe b = 0) (hab : cdDot a b = 0) :
    cdMul a b = cdNeg (cdMul b a) := by
  have hReAB : cdRe (cdAdd a b) = 0 := by rw [cdRe_add0, ha, hb]; ring0
  have hsq := cd3_imag_sq (cdAdd a b) hReAB
  rw [cdMul_add_left, cdMul_add_right, cdMul_add_right,
      cd3_imag_sq a ha, cd3_imag_sq b hb,
      cdNormSq_add_polar0, hab] at hsq
  have hnorm : cdNormSq a + cdNormSq b + 2 * (0 : R) = cdNormSq a + cdNormSq b := by ring0
  rw [hnorm, cdScale_add_left, cdNeg_add] at hsq
  have hlhs :
      cdAdd (cdAdd (cdNeg (cdScale (cdNormSq a) cdOne)) (cdMul a b))
            (cdAdd (cdMul b a) (cdNeg (cdScale (cdNormSq b) cdOne))) =
      cdAdd (cdAdd (cdNeg (cdScale (cdNormSq a) cdOne)) (cdNeg (cdScale (cdNormSq b) cdOne)))
            (cdAdd (cdMul a b) (cdMul b a)) := by
    rw [cdAdd_comm (cdMul b a) (cdNeg (cdScale (cdNormSq b) cdOne))]
    exact cdAdd_four_swap _ _ _ _
  rw [hlhs] at hsq
  have hzero : cdAdd (cdMul a b) (cdMul b a) = cdZero :=
    cdAdd_cancel_left0 (hsq.trans (cdAdd_zero_right _).symm)
  have hres := congrArg (fun w => cdAdd w (cdNeg (cdMul b a))) hzero
  rw [cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right, cdAdd_zero_left] at hres
  exact hres

/-- The product of two orthogonal purely imaginary octonions is purely imaginary. -/
theorem cd3_re_mul_imag_orth {R : Type} [CommRing R] (a b : CD R 3)
    (ha : cdRe a = 0) (hb : cdRe b = 0) (hab : cdDot a b = 0) :
    cdRe (cdMul a b) = 0 := by
  let _ := ha  -- Retain the published argument name; only the second factor needs zero real part.
  rw [cd_re_mul_imag_dot0 a b hb, hab]; ring0

/-- The octonion associator `[x, y, z] = (xy)z - x(yz)` is skew-symmetric in `(x, y)`. -/
theorem cd3_assoc_skew_left {R : Type} [CommRing R] (x y z : CD R 3) :
    cdSub (cdMul (cdMul x y) z) (cdMul x (cdMul y z)) =
      cdNeg (cdSub (cdMul (cdMul y x) z) (cdMul y (cdMul x z))) := by
  have h := cd3_left_alt (cdAdd x y) z
  repeat (first | rw [cdMul_add_left] at h | rw [cdMul_add_right] at h
                | rw [cd3_left_alt x z] at h | rw [cd3_left_alt y z] at h)
  have hLHS :
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul x (cdMul y z)))
            (cdAdd (cdMul y (cdMul x z)) (cdMul (cdMul y y) z)) =
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul (cdMul y y) z))
            (cdAdd (cdMul x (cdMul y z)) (cdMul y (cdMul x z))) := by
    rw [cdAdd_comm (cdMul y (cdMul x z)) (cdMul (cdMul y y) z)]
    exact cdAdd_four_swap _ _ _ _
  have hRHS :
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul (cdMul x y) z))
            (cdAdd (cdMul (cdMul y x) z) (cdMul (cdMul y y) z)) =
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul (cdMul y y) z))
            (cdAdd (cdMul (cdMul x y) z) (cdMul (cdMul y x) z)) := by
    rw [cdAdd_comm (cdMul (cdMul y x) z) (cdMul (cdMul y y) z)]
    exact cdAdd_four_swap _ _ _ _
  rw [hLHS, hRHS] at h
  have hcore := cdAdd_cancel_left0 h
  have hfinal := cdSub_of_add_eq0 hcore.symm
  rw [hfinal, cdNeg_sub]

/-- The octonion associator `[x, y, z] = (xy)z - x(yz)` is skew-symmetric in `(y, z)`. -/
theorem cd3_assoc_skew_right {R : Type} [CommRing R] (x y z : CD R 3) :
    cdSub (cdMul (cdMul x y) z) (cdMul x (cdMul y z)) =
      cdNeg (cdSub (cdMul (cdMul x z) y) (cdMul x (cdMul z y))) := by
  have h := cd3_right_alt (cdAdd y z) x
  repeat (first | rw [cdMul_add_left] at h | rw [cdMul_add_right] at h
                | rw [cd3_right_alt y x] at h | rw [cd3_right_alt z x] at h)
  have hLHS :
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul (cdMul x z) y))
            (cdAdd (cdMul (cdMul x y) z) (cdMul x (cdMul z z))) =
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul x (cdMul z z)))
            (cdAdd (cdMul (cdMul x z) y) (cdMul (cdMul x y) z)) := by
    rw [cdAdd_comm (cdMul (cdMul x y) z) (cdMul x (cdMul z z))]
    exact cdAdd_four_swap _ _ _ _
  have hRHS :
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul x (cdMul y z)))
            (cdAdd (cdMul x (cdMul z y)) (cdMul x (cdMul z z))) =
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul x (cdMul z z)))
            (cdAdd (cdMul x (cdMul y z)) (cdMul x (cdMul z y))) := by
    rw [cdAdd_comm (cdMul x (cdMul z y)) (cdMul x (cdMul z z))]
    exact cdAdd_four_swap _ _ _ _
  rw [hLHS, hRHS] at h
  have hcore := cdAdd_cancel_left0 h
  rw [cdAdd_comm (cdMul (cdMul x z) y)] at hcore
  have hfinal := cdSub_of_add_eq0 hcore
  rw [hfinal, cdNeg_sub]

/-- Helper: cancellation from `a - b = a - c → b = c` and `a - b = c - b → a = c`. -/
theorem cdSub_cancel_left {R : Type} [CommRing R] {n : Nat} {a b c : CD R n}
    (h : cdSub a b = cdSub a c) : b = c := by
  have h1 := congrArg (fun w => cdNeg (cdAdd (cdNeg a) w)) h
  rw [cdSub_eq_add_neg, cdSub_eq_add_neg,
      ← cdAdd_assoc, ← cdAdd_assoc, cdAdd_comm (cdNeg a) a, cdAdd_neg_cancel,
      cdAdd_zero_left, cdAdd_zero_left, cdNeg_neg, cdNeg_neg] at h1
  exact h1

theorem cdSub_cancel_right {R : Type} [CommRing R] {n : Nat} {a b c : CD R n}
    (h : cdSub a b = cdSub c b) : a = c := by
  have h1 := congrArg (fun w => cdAdd w b) h
  rw [cdSub_eq_add_neg, cdSub_eq_add_neg,
      cdAdd_assoc, cdAdd_assoc, cdAdd_comm (cdNeg b) b, cdAdd_neg_cancel,
      cdAdd_zero_right, cdAdd_zero_right] at h1
  exact h1

/-- **Basic-Triple Anti-Associativity Theorem (4-line conceptual proof over ANY ring `R`):**
    If `u, v, p` are purely imaginary mutually orthogonal octonions with `p ⊥ u*v`,
    then:
    1. `u * (p * v) = (u * v) * p`
    2. `(u * p) * v = - ((u * v) * p)`
    3. `(u * p) * v = - (u * (p * v))` (exact sedenion zero-divisor condition!) -/
theorem basic_triple_anti_assoc {R : Type} [CommRing R] (u v p : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hp : cdRe p = 0)
    (huv : cdDot u v = 0) (hup : cdDot u p = 0) (hvp : cdDot v p = 0)
    (huvp : cdDot (cdMul u v) p = 0) :
    cdMul u (cdMul p v) = cdMul (cdMul u v) p ∧
    cdMul (cdMul u p) v = cdNeg (cdMul (cdMul u v) p) ∧
    cdMul (cdMul u p) v = cdNeg (cdMul u (cdMul p v)) := by
  have huvRe : cdRe (cdMul u v) = 0 := cd3_re_mul_imag_orth u v hu hv huv
  have hpu : cdMul p u = cdNeg (cdMul u p) := cd3_imag_anticomm p u hp hu (by rw [cdDot_comm]; exact hup)
  have hvp' : cdMul v p = cdNeg (cdMul p v) := cd3_imag_anticomm v p hv hp hvp
  have hpuv : cdMul p (cdMul u v) = cdNeg (cdMul (cdMul u v) p) :=
    cd3_imag_anticomm p (cdMul u v) hp huvRe (by rw [cdDot_comm]; exact huvp)
  have h1 : cdMul u (cdMul p v) = cdMul (cdMul u v) p := by
    have hsk := cd3_assoc_skew_left u p v
    rw [hpu, hpuv, cdMul_neg_left, cdNeg_sub, cdSub_eq_add_neg, cdSub_eq_add_neg,
        cdNeg_neg, cdAdd_comm (cdNeg (cdMul (cdMul u v) p)),
        ← cdSub_eq_add_neg, ← cdSub_eq_add_neg] at hsk
    exact cdSub_cancel_left hsk
  have h2 : cdMul (cdMul u p) v = cdNeg (cdMul (cdMul u v) p) := by
    have hsk := cd3_assoc_skew_right u p v
    rw [hvp', cdMul_neg_right, cdNeg_sub, cdSub_eq_add_neg, cdSub_eq_add_neg,
        cdAdd_comm (cdNeg (cdMul u (cdMul p v))) (cdNeg (cdMul (cdMul u v) p)),
        ← cdSub_eq_add_neg, ← cdSub_eq_add_neg] at hsk
    exact cdSub_cancel_right hsk
  exact ⟨h1, h2, by rw [h2, h1]⟩

/-! ## 2. Basic Octonion Triples, 16D Zero-Divisor Pairs, and `G₂ = Aut(O)` -/

/-- A basic octonion triple `(u, v, p)` in `CD R 3`: three unit purely imaginary
    mutually orthogonal octonions with `p ⊥ u * v` (`6 + 5 + 3 = 14 = dim G₂` DOF). -/
structure BasicTriple (R : Type) [CommRing R] where
  u : CD R 3
  v : CD R 3
  p : CD R 3
  huRe : cdRe u = 0
  hvRe : cdRe v = 0
  hpRe : cdRe p = 0
  huUnit : cdNormSq u = 1
  hvUnit : cdNormSq v = 1
  hpUnit : cdNormSq p = 1
  huvOrth : cdDot u v = 0
  hupOrth : cdDot u p = 0
  hvpOrth : cdDot v p = 0
  huvpOrth : cdDot (cdMul u v) p = 0

/-- A normalized 16D sedenion zero-divisor pair `(A, X)` with `A = (u, v)`,
    `X = (p, q)`, `‖u‖² = ‖v‖² = ‖p‖² = 1`, `u ⊥ v` imaginary, and `A * X = 0`. -/
structure UnitZDPair (R : Type) [CommRing R] where
  u : CD R 3
  v : CD R 3
  p : CD R 3
  q : CD R 3
  huRe : cdRe u = 0
  hvRe : cdRe v = 0
  huUnit : cdNormSq u = 1
  hvUnit : cdNormSq v = 1
  hpUnit : cdNormSq p = 1
  huvOrth : cdDot u v = 0
  hZero : cdMul (n := 4) (u, v) (p, q) = cdZero

/-- Every basic triple `(u, v, p)` canonically produces a 16D sedenion zero-divisor pair. -/
def tripleToZD {R : Type} [CommRing R] (t : BasicTriple R) : UnitZDPair R where
  u := t.u
  v := t.v
  p := t.p
  q := cdMul (cdMul t.v (cdConj t.p)) t.u
  huRe := t.huRe
  hvRe := t.hvRe
  huUnit := t.huUnit
  hvUnit := t.hvUnit
  hpUnit := t.hpUnit
  huvOrth := t.huvOrth
  hZero := by
    have hanti := (basic_triple_anti_assoc t.u t.v t.p t.huRe t.hvRe t.hpRe
                     t.huvOrth t.hupOrth t.hvpOrth t.huvpOrth).2.2
    exact (sedenion_zd_iff_anti_assoc t.u t.v t.p _
             (cd3_isImag_of_re_zero t.u t.huRe)
             (cd3_isImag_of_re_zero t.v t.hvRe)
             t.huUnit t.hvUnit).mpr ⟨rfl, hanti⟩

/-- Every normalized 16D sedenion zero-divisor pair over `Int` canonically
    recovers a unique basic octonion triple `(u, v, p)`. -/
def zdToTripleInt (z : UnitZDPair Int) : BasicTriple Int :=
  have huImag := cd3_isImag_of_re_zero z.u z.huRe
  have hvImag := cd3_isImag_of_re_zero z.v z.hvRe
  have horth := sedenion_zd_kernel_4d_orth_int z.u z.v z.p z.q
                  huImag hvImag z.huUnit z.hvUnit z.huvOrth z.hZero
  { u := z.u
    v := z.v
    p := z.p
    huRe := z.huRe
    hvRe := z.hvRe
    hpRe := (cd3_isImag_iff_re_zero_int z.p).mp ((cd3_isImag_iff_dot_one_int z.p).mpr horth.1)
    huUnit := z.huUnit
    hvUnit := z.hvUnit
    hpUnit := z.hpUnit
    huvOrth := z.huvOrth
    hupOrth := by rw [cdDot_comm]; exact horth.2.1
    hvpOrth := by rw [cdDot_comm]; exact horth.2.2.1
    huvpOrth := by rw [cdDot_comm]; exact horth.2.2.2 }

/-- **Bijection 1 (`BasicTriple Int ≃ UnitZDPair Int`):**
    `tripleToZD` and `zdToTripleInt` are exact two-sided inverses! -/
theorem triple_zd_bijection_int :
    (∀ t : BasicTriple Int, zdToTripleInt (tripleToZD t) = t) ∧
    (∀ z : UnitZDPair Int, tripleToZD (zdToTripleInt z) = z) := by
  constructor
  · intro t; cases t; rfl
  · intro z
    have hq : z.q = cdMul (cdMul z.v (cdConj z.p)) z.u :=
      ((sedenion_zd_iff_anti_assoc z.u z.v z.p z.q
          (cd3_isImag_of_re_zero z.u z.huRe)
          (cd3_isImag_of_re_zero z.v z.hvRe)
          z.huUnit z.hvUnit).mp z.hZero).1
    cases z
    dsimp only [tripleToZD, zdToTripleInt] at hq ⊢
    congr 1; exact hq.symm

/-! ### Constructing an Octonion Automorphism (`G₂`) from Any Basic Triple -/

/-- Quaternion subalgebra embedding `CD R 2 → CD R 3` generated by `(u, v)`. -/
def qFrame {R : Type} [CommRing R] (u v : CD R 3) (q : CD R 2) : CD R 3 :=
  cdAdd (cdAdd (cdScale q.1.1 cdOne) (cdScale q.1.2 u))
        (cdAdd (cdScale q.2.1 v)     (cdScale q.2.2 (cdMul u v)))

/-- Full octonion frame map `CD R 3 → CD R 3` generated by a basic triple `(u, v, p)`:
    maps `(q, r) ↦ qFrame(q) + qFrame(r) * p`. -/
def tripleFrameMap {R : Type} [CommRing R] (t : BasicTriple R) (x : CD R 3) : CD R 3 :=
  cdAdd (qFrame t.u t.v x.1) (cdMul (qFrame t.u t.v x.2) t.p)

theorem cdScale_neg_scalar {R : Type} [CommRing R] {n : Nat} (c : R) (w : CD R n) :
    cdScale (-c) w = cdNeg (cdScale c w) := by
  have h := cdScale_add_left c (-c) w
  have h0 : c + -c = 0 := by ring0
  rw [h0, cdScale_zero] at h
  have h' := congrArg (fun z => cdAdd (cdNeg (cdScale c w)) z) h
  rw [cdAdd_zero_right, ← cdAdd_assoc, cdAdd_comm (cdNeg (cdScale c w)),
      cdAdd_neg_cancel, cdAdd_zero_left] at h'
  exact h'.symm

/-- Helper: `qFrame` is additive, preserves scaling, negation, and conjugation. -/
theorem qFrame_add {R : Type} [CommRing R] (u v : CD R 3) (x y : CD R 2) :
    qFrame u v (cdAdd x y) = cdAdd (qFrame u v x) (qFrame u v y) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  change cdAdd (cdAdd (cdScale (a0 + b0) cdOne) (cdScale (a1 + b1) u))
               (cdAdd (cdScale (a2 + b2) v)     (cdScale (a3 + b3) (cdMul u v))) =
         cdAdd (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                      (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
               (cdAdd (cdAdd (cdScale b0 cdOne) (cdScale b1 u))
                      (cdAdd (cdScale b2 v)     (cdScale b3 (cdMul u v))))
  rw [cdScale_add_left, cdScale_add_left, cdScale_add_left, cdScale_add_left,
      cdAdd_four_swap (cdAdd (cdScale a0 cdOne) (cdScale a1 u)),
      cdAdd_four_swap (cdScale a0 cdOne),
      cdAdd_four_swap (cdScale a2 v)]

theorem qFrame_scale {R : Type} [CommRing R] (u v : CD R 3) (s : R) (x : CD R 2) :
    qFrame u v (cdScale s x) = cdScale s (qFrame u v x) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  change cdAdd (cdAdd (cdScale (s * a0) cdOne) (cdScale (s * a1) u))
               (cdAdd (cdScale (s * a2) v)     (cdScale (s * a3) (cdMul u v))) =
         cdScale s (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                          (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
  rw [cdScale_add_right, cdScale_add_right, cdScale_add_right,
      cdScale_mul, cdScale_mul, cdScale_mul, cdScale_mul]

theorem qFrame_neg {R : Type} [CommRing R] (u v : CD R 3) (x : CD R 2) :
    qFrame u v (cdNeg x) = cdNeg (qFrame u v x) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  change cdAdd (cdAdd (cdScale (-a0) cdOne) (cdScale (-a1) u))
               (cdAdd (cdScale (-a2) v)     (cdScale (-a3) (cdMul u v))) =
         cdNeg (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                      (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
  rw [cdScale_neg_scalar, cdScale_neg_scalar, cdScale_neg_scalar, cdScale_neg_scalar,
      cdNeg_add, cdNeg_add, cdNeg_add]

theorem qFrame_conj {R : Type} [CommRing R] (u v : CD R 3)
    (huRe : cdRe u = 0) (hvRe : cdRe v = 0) (huvOrth : cdDot u v = 0) (x : CD R 2) :
    qFrame u v (cdConj x) = cdConj (qFrame u v x) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  have huIm : cdConj u = cdNeg u := cd3_isImag_of_re_zero u huRe
  have hvIm : cdConj v = cdNeg v := cd3_isImag_of_re_zero v hvRe
  have huvIm : cdConj (cdMul u v) = cdNeg (cdMul u v) :=
    cd3_isImag_of_re_zero (cdMul u v) (cd3_re_mul_imag_orth u v huRe hvRe huvOrth)
  change cdAdd (cdAdd (cdScale a0 cdOne)    (cdScale (-a1) u))
               (cdAdd (cdScale (-a2) v)     (cdScale (-a3) (cdMul u v))) =
         cdConj (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                       (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
  rw [cdConj_add, cdConj_add, cdConj_add,
      cdConj_scale, cdConj_scale, cdConj_scale, cdConj_scale,
      cdConj_one, huIm, hvIm, huvIm,
      cdScale_neg, cdScale_neg, cdScale_neg,
      cdScale_neg_scalar, cdScale_neg_scalar, cdScale_neg_scalar]

/-- Quaternion multiplication table inside `CD R 3` for unit orthogonal imaginary `u, v`. -/
theorem qFrame_basis_mul {R : Type} [CommRing R] (u v : CD R 3)
    (huRe : cdRe u = 0) (hvRe : cdRe v = 0)
    (huUnit : cdNormSq u = 1) (hvUnit : cdNormSq v = 1)
    (huvOrth : cdDot u v = 0) :
    cdMul u u = cdNeg cdOne ∧
    cdMul v v = cdNeg cdOne ∧
    cdMul v u = cdNeg (cdMul u v) ∧
    cdMul u (cdMul u v) = cdNeg v ∧
    cdMul (cdMul u v) u = v ∧
    cdMul v (cdMul u v) = u ∧
    cdMul (cdMul u v) v = cdNeg u ∧
    cdMul (cdMul u v) (cdMul u v) = cdNeg cdOne := by
  have hu2 : cdMul u u = cdNeg cdOne := by
    rw [cd3_imag_sq u huRe, huUnit, cdScale_one]
  have hv2 : cdMul v v = cdNeg cdOne := by
    rw [cd3_imag_sq v hvRe, hvUnit, cdScale_one]
  have hvu : cdMul v u = cdNeg (cdMul u v) :=
    cd3_imag_anticomm v u hvRe huRe (by rw [cdDot_comm]; exact huvOrth)
  have huuv : cdMul u (cdMul u v) = cdNeg v := by
    rw [cd3_left_alt, hu2, cdMul_neg_left, cdMul_one_left]
  have huvu : cdMul (cdMul u v) u = v := by
    rw [cd3_flexible, hvu, cdMul_neg_right, huuv, cdNeg_neg]
  have huvv : cdMul (cdMul u v) v = cdNeg u := by
    rw [cd3_right_alt, hv2, cdMul_neg_right, cdMul_one_right]
  have hvuv : cdMul v (cdMul u v) = u := by
    rw [← cd3_flexible, hvu, cdMul_neg_left, huvv, cdNeg_neg]
  have huv2 : cdMul (cdMul u v) (cdMul u v) = cdNeg cdOne := by
    rw [cd3_imag_sq (cdMul u v) (cd3_re_mul_imag_orth u v huRe hvRe huvOrth),
        cd3_normSq_mul, huUnit, hvUnit]
    have h1 : (1 : R) * 1 = 1 := by ring0
    rw [h1, cdScale_one]
  exact ⟨hu2, hv2, hvu, huuv, huvu, hvuv, huvv, huv2⟩

theorem cdMul_quat {R : Type} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    cdMul (n := 2) ((a0, a1), (a2, a3)) ((b0, b1), (b2, b3)) =
      ((a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2),
       (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)) := by
  dsimp only [cdMul, cdConj, cdNeg, cdAdd, cdSub]
  exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))

/-- `qFrame u v` is an exact algebra homomorphism `CD R 2 → CD R 3`! -/
theorem qFrame_mul {R : Type} [CommRing R] (u v : CD R 3)
    (huRe : cdRe u = 0) (hvRe : cdRe v = 0)
    (huUnit : cdNormSq u = 1) (hvUnit : cdNormSq v = 1)
    (huvOrth : cdDot u v = 0) (x y : CD R 2) :
    cdMul (qFrame u v x) (qFrame u v y) = qFrame u v (cdMul x y) := by
  have ⟨hu2, hv2, hvu, huuv, huvu, hvuv, huvv, huv2⟩ :=
    qFrame_basis_mul u v huRe hvRe huUnit hvUnit huvOrth
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rw [cdMul_quat]
  dsimp only [qFrame]
  have hnegS : ∀ (c : R) (w : CD R 3), cdNeg (cdScale c w) = cdScale (-c) w :=
    fun c w => (cdScale_neg_scalar c w).symm
  repeat (first
    | rw [cdMul_add_left] | rw [cdMul_add_right]
    | rw [cdMul_scale_left] | rw [cdMul_scale_right]
    | rw [cdScale_add_right] | rw [cdMul_one_left] | rw [cdMul_one_right]
    | rw [hu2] | rw [hv2] | rw [hvu] | rw [huuv] | rw [huvu] | rw [hvuv] | rw [huvv] | rw [huv2]
    | rw [cdScale_neg] | rw [← cdScale_mul] | rw [hnegS])
  have hswap1 : ∀ (x0 x1 x2 x3 : CD R 3),
      cdAdd (cdAdd x0 x1) (cdAdd x2 x3) = cdAdd (cdAdd x1 x0) (cdAdd x3 x2) := by
    intro x0 x1 x2 x3; rw [cdAdd_comm x0 x1, cdAdd_comm x2 x3]
  have hswap2 : ∀ (x0 x1 x2 x3 : CD R 3),
      cdAdd (cdAdd x0 x1) (cdAdd x2 x3) = cdAdd (cdAdd x2 x3) (cdAdd x0 x1) := by
    intro x0 x1 x2 x3; rw [cdAdd_comm]
  have hswap3 : ∀ (x0 x1 x2 x3 : CD R 3),
      cdAdd (cdAdd x0 x1) (cdAdd x2 x3) = cdAdd (cdAdd x3 x2) (cdAdd x1 x0) := by
    intro x0 x1 x2 x3; rw [cdAdd_comm, cdAdd_comm x2 x3, cdAdd_comm x0 x1]
  rw [hswap1 (cdScale (a1 * b0) u) (cdScale (-(a1 * b1)) cdOne)
             (cdScale (a1 * b2) (cdMul u v)) (cdScale (-(a1 * b3)) v)]
  rw [hswap2 (cdScale (a2 * b0) v) (cdScale (-(a2 * b1)) (cdMul u v))
             (cdScale (-(a2 * b2)) cdOne) (cdScale (a2 * b3) u)]
  rw [hswap3 (cdScale (a3 * b0) (cdMul u v)) (cdScale (a3 * b1) v)
             (cdScale (-(a3 * b2)) u) (cdScale (-(a3 * b3)) cdOne)]
  have hcomb : ∀ (w0 w1 w2 w3 z0 z1 z2 z3 : CD R 3),
      cdAdd (cdAdd (cdAdd w0 w1) (cdAdd w2 w3)) (cdAdd (cdAdd z0 z1) (cdAdd z2 z3)) =
      cdAdd (cdAdd (cdAdd w0 z0) (cdAdd w1 z1)) (cdAdd (cdAdd w2 z2) (cdAdd w3 z3)) := by
    intro w0 w1 w2 w3 z0 z1 z2 z3
    rw [cdAdd_four_swap (cdAdd w0 w1), cdAdd_four_swap w0 w1, cdAdd_four_swap w2 w3]
  rw [hcomb (cdScale (a0 * b0) cdOne) (cdScale (a0 * b1) u)
            (cdScale (a0 * b2) v) (cdScale (a0 * b3) (cdMul u v)),
      hcomb (cdScale (-(a2 * b2)) cdOne) (cdScale (a2 * b3) u)
            (cdScale (a2 * b0) v) (cdScale (-(a2 * b1)) (cdMul u v)),
      hcomb]
  repeat rw [← cdScale_add_left]
  have hlin : ∀ (c0 c1 c2 c3 d0 d1 d2 d3 : R) (e0 e1 e2 e3 : CD R 3),
      c0 = d0 → c1 = d1 → c2 = d2 → c3 = d3 →
      cdAdd (cdAdd (cdScale c0 e0) (cdScale c1 e1)) (cdAdd (cdScale c2 e2) (cdScale c3 e3)) =
      cdAdd (cdAdd (cdScale d0 e0) (cdScale d1 e1)) (cdAdd (cdScale d2 e2) (cdScale d3 e3)) := by
    intro c0 c1 c2 c3 d0 d1 d2 d3 e0 e1 e2 e3 h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  apply hlin <;> ring0

/-- The 3 Cayley–Dickson doubling relations of a basic triple `(u, v, p)` on the
    basis `{1, u, v, uv}`:
    1. `q * (r * p) = (r * q) * p`
    2. `(r * p) * q = (r * q̄) * p`
    3. `(q * p) * (r * p) = - (r̄ * q)` -/
theorem basicTriple_cd_rules {R : Type} [CommRing R] (t : BasicTriple R) :
    (∀ x y : CD R 2,
      cdMul (qFrame t.u t.v x) (cdMul (qFrame t.u t.v y) t.p) =
        cdMul (qFrame t.u t.v (cdMul y x)) t.p) ∧
    (∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (qFrame t.u t.v y) =
        cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p) ∧
    (∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (cdMul (qFrame t.u t.v y) t.p) =
        cdNeg (qFrame t.u t.v (cdMul (cdConj y) x))) := by
  have ⟨hu2, hv2, hvu, huuv, huvu, hvuv, huvv, huv2⟩ :=
    qFrame_basis_mul t.u t.v t.huRe t.hvRe t.huUnit t.hvUnit t.huvOrth
  have huvRe : cdRe (cdMul t.u t.v) = 0 := cd3_re_mul_imag_orth t.u t.v t.huRe t.hvRe t.huvOrth
  have hp2 : cdMul t.p t.p = cdNeg cdOne := by
    rw [cd3_imag_sq t.p t.hpRe, t.hpUnit, cdScale_one]
  have hpIm : cdIsImag t.p := cd3_isImag_of_re_zero t.p t.hpRe
  have hup_ac : cdMul t.p t.u = cdNeg (cdMul t.u t.p) :=
    cd3_imag_anticomm t.p t.u t.hpRe t.huRe (by rw [cdDot_comm]; exact t.hupOrth)
  have hvp_ac : cdMul t.p t.v = cdNeg (cdMul t.v t.p) :=
    cd3_imag_anticomm t.p t.v t.hpRe t.hvRe (by rw [cdDot_comm]; exact t.hvpOrth)
  have huvp_ac : cdMul t.p (cdMul t.u t.v) = cdNeg (cdMul (cdMul t.u t.v) t.p) :=
    cd3_imag_anticomm t.p (cdMul t.u t.v) t.hpRe huvRe (by rw [cdDot_comm]; exact t.huvpOrth)
  have h_trip : ∀ (a b : CD R 3),
      cdRe a = 0 → cdRe b = 0 → cdDot a b = 0 →
      cdDot a t.p = 0 → cdDot b t.p = 0 → cdDot (cdMul a b) t.p = 0 →
      cdMul a (cdMul b t.p) = cdMul (cdMul b a) t.p ∧
      cdMul (cdMul a t.p) b = cdNeg (cdMul (cdMul a b) t.p) := by
    intro a b ha hb hab hap hbp habp
    have ⟨h1, h2, _⟩ := basic_triple_anti_assoc a b t.p ha hb t.hpRe hab hap hbp habp
    have hbp_ac : cdMul b t.p = cdNeg (cdMul t.p b) := cd3_imag_anticomm b t.p hb t.hpRe hbp
    have hba : cdMul b a = cdNeg (cdMul a b) :=
      cd3_imag_anticomm b a hb ha (by rw [cdDot_comm]; exact hab)
    constructor
    · rw [hbp_ac, cdMul_neg_right, h1, hba, cdMul_neg_left]
    · exact h2
  have hu_uv_orth : cdDot t.u (cdMul t.u t.v) = 0 := by
    have h1 := cd_re_mul_imag_dot0 t.u (cdMul t.u t.v) huvRe
    rw [huuv, cdRe_neg0, t.hvRe] at h1
    have h2 := congrArg Neg.neg h1
    have h3 : -(-(0 : R)) = 0 := by ring0
    have h4 : -(-cdDot t.u (cdMul t.u t.v)) = cdDot t.u (cdMul t.u t.v) := by ring0
    rw [h3, h4] at h2; exact h2.symm
  have hv_uv_orth : cdDot t.v (cdMul t.u t.v) = 0 := by
    have h1 := cd_re_mul_imag_dot0 t.v (cdMul t.u t.v) huvRe
    rw [hvuv, t.huRe] at h1
    have h2 := congrArg Neg.neg h1
    have h3 : -(0 : R) = 0 := by ring0
    have h4 : -(-cdDot t.v (cdMul t.u t.v)) = cdDot t.v (cdMul t.u t.v) := by ring0
    rw [h3, h4] at h2; exact h2.symm
  have hdot_neg_l : ∀ (a b : CD R 3), cdDot (cdNeg a) b = -cdDot a b := by
    intro a b; rw [cdDot_comm, cdDot_neg_right, cdDot_comm]
  have ⟨hu_vp, _⟩ := h_trip t.u t.v t.huRe t.hvRe t.huvOrth t.hupOrth t.hvpOrth t.huvpOrth
  have ⟨hv_up, _⟩ := h_trip t.v t.u t.hvRe t.huRe
    (by rw [cdDot_comm]; exact t.huvOrth) t.hvpOrth t.hupOrth
    (by rw [hvu, hdot_neg_l, t.huvpOrth]; ring0)
  have ⟨hu_uvp, _⟩ := h_trip t.u (cdMul t.u t.v) t.huRe huvRe hu_uv_orth
    t.hupOrth t.huvpOrth (by rw [huuv, hdot_neg_l, t.hvpOrth]; ring0)
  have ⟨huv_up, _⟩ := h_trip (cdMul t.u t.v) t.u huvRe t.huRe
    (by rw [cdDot_comm]; exact hu_uv_orth) t.huvpOrth t.hupOrth
    (by rw [huvu]; exact t.hvpOrth)
  have ⟨hv_uvp, _⟩ := h_trip t.v (cdMul t.u t.v) t.hvRe huvRe hv_uv_orth
    t.hvpOrth t.huvpOrth (by rw [hvuv]; exact t.hupOrth)
  have ⟨huv_vp, _⟩ := h_trip (cdMul t.u t.v) t.v huvRe t.hvRe
    (by rw [cdDot_comm]; exact hv_uv_orth) t.huvpOrth t.hvpOrth
    (by rw [huvv, hdot_neg_l, t.hupOrth]; ring0)
  have hu_up : cdMul t.u (cdMul t.u t.p) = cdMul (cdMul t.u t.u) t.p := cd3_left_alt t.u t.p
  have hv_vp : cdMul t.v (cdMul t.v t.p) = cdMul (cdMul t.v t.v) t.p := cd3_left_alt t.v t.p
  have huv_uvp : cdMul (cdMul t.u t.v) (cdMul (cdMul t.u t.v) t.p) =
      cdMul (cdMul (cdMul t.u t.v) (cdMul t.u t.v)) t.p := cd3_left_alt (cdMul t.u t.v) t.p
  have hRule1 : ∀ x y : CD R 2,
      cdMul (qFrame t.u t.v x) (cdMul (qFrame t.u t.v y) t.p) =
        cdMul (qFrame t.u t.v (cdMul y x)) t.p := by
    intro ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
    rw [← qFrame_mul t.u t.v t.huRe t.hvRe t.huUnit t.hvUnit t.huvOrth]
    dsimp only [qFrame]
    repeat (first
      | rw [cdMul_add_left] | rw [cdMul_add_right]
      | rw [cdMul_scale_left] | rw [cdMul_scale_right]
      | rw [cdScale_add_right] | rw [cdMul_one_left] | rw [cdMul_one_right]
      | rw [hu_up] | rw [hu_vp] | rw [hu_uvp]
      | rw [hv_up] | rw [hv_vp] | rw [hv_uvp]
      | rw [huv_up] | rw [huv_vp] | rw [huv_uvp]
      | rw [← cdScale_mul])
    have hmulc : ∀ (r s : R), r * s = s * r := fun r s => by ring0
    rw [hmulc b0 a0, hmulc b0 a1, hmulc b0 a2, hmulc b0 a3,
        hmulc b1 a0, hmulc b1 a1, hmulc b1 a2, hmulc b1 a3,
        hmulc b2 a0, hmulc b2 a1, hmulc b2 a2, hmulc b2 a3,
        hmulc b3 a0, hmulc b3 a1, hmulc b3 a2, hmulc b3 a3]
    have hT4 : ∀ (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : CD R 3),
        cdAdd (cdAdd (cdAdd (cdAdd m00 m01) (cdAdd m02 m03)) (cdAdd (cdAdd m10 m11) (cdAdd m12 m13)))
              (cdAdd (cdAdd (cdAdd m20 m21) (cdAdd m22 m23)) (cdAdd (cdAdd m30 m31) (cdAdd m32 m33))) =
        cdAdd (cdAdd (cdAdd (cdAdd m00 m10) (cdAdd m20 m30)) (cdAdd (cdAdd m01 m11) (cdAdd m21 m31)))
              (cdAdd (cdAdd (cdAdd m02 m12) (cdAdd m22 m32)) (cdAdd (cdAdd m03 m13) (cdAdd m23 m33))) := by
      intro m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33
      rw [cdAdd_four_swap (cdAdd m00 m01) (cdAdd m02 m03),
          cdAdd_four_swap (cdAdd m20 m21) (cdAdd m22 m23),
          cdAdd_four_swap (cdAdd (cdAdd m00 m01) (cdAdd m10 m11)),
          cdAdd_four_swap m00 m01, cdAdd_four_swap m20 m21,
          cdAdd_four_swap m02 m03, cdAdd_four_swap m22 m23,
          cdAdd_four_swap (cdAdd m00 m10), cdAdd_four_swap (cdAdd m02 m12)]
    exact hT4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hp_comm : ∀ z : CD R 2, cdMul t.p (qFrame t.u t.v z) = cdMul (qFrame t.u t.v (cdConj z)) t.p := by
    intro ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
    change cdMul t.p (cdAdd (cdAdd (cdScale z0 cdOne) (cdScale z1 t.u))
                            (cdAdd (cdScale z2 t.v)   (cdScale z3 (cdMul t.u t.v)))) =
           cdMul (cdAdd (cdAdd (cdScale z0 cdOne)    (cdScale (-z1) t.u))
                        (cdAdd (cdScale (-z2) t.v)   (cdScale (-z3) (cdMul t.u t.v)))) t.p
    repeat (first
      | rw [cdMul_add_left] | rw [cdMul_add_right]
      | rw [cdMul_scale_left] | rw [cdMul_scale_right]
      | rw [cdMul_one_left] | rw [cdMul_one_right]
      | rw [hup_ac] | rw [hvp_ac] | rw [huvp_ac]
      | rw [cdScale_neg] | rw [cdScale_neg_scalar] | rw [cdMul_neg_left])
  have hRule2 : ∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (qFrame t.u t.v y) =
        cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p := by
    intro x y
    have hconj : cdConj (cdMul (cdMul (qFrame t.u t.v x) t.p) (qFrame t.u t.v y)) =
                 cdConj (cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p) := by
      rw [cdConj_mul, cdConj_mul, ← qFrame_conj _ _ t.huRe t.hvRe t.huvOrth,
          ← qFrame_conj _ _ t.huRe t.hvRe t.huvOrth, hpIm, cdMul_neg_left, cdMul_neg_right,
          hp_comm, cdConj_involutive, hRule1 (cdConj y) x,
          cdConj_mul, hpIm, cdMul_neg_left, ← qFrame_conj _ _ t.huRe t.hvRe t.huvOrth,
          hp_comm, cdConj_involutive]
    have hinv := congrArg cdConj hconj
    rw [cdConj_involutive, cdConj_involutive] at hinv
    exact hinv
  have hRule3 : ∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (cdMul (qFrame t.u t.v y) t.p) =
        cdNeg (qFrame t.u t.v (cdMul (cdConj y) x)) := by
    intro x y
    let X := qFrame t.u t.v x
    let Y := qFrame t.u t.v y
    have hsk := cd3_assoc_skew_right (cdMul X t.p) (cdMul Y t.p) t.p
    have hXp_p : cdMul (cdMul X t.p) t.p = cdNeg X := by
      rw [cd3_right_alt, hp2, cdMul_neg_right, cdMul_one_right]
    have hYp_p : cdMul (cdMul Y t.p) t.p = cdNeg Y := by
      rw [cd3_right_alt, hp2, cdMul_neg_right, cdMul_one_right]
    have hp_Yp : cdMul t.p (cdMul Y t.p) = cdNeg (qFrame t.u t.v (cdConj y)) := by
      rw [← cd3_flexible, hp_comm, cd3_right_alt, hp2, cdMul_neg_right, cdMul_one_right]
    rw [hYp_p, hXp_p, hp_Yp,
        cdMul_neg_right, cdMul_neg_left, cdMul_neg_right,
        hRule2 x y, hRule1 x y, hRule2 x (cdConj y), cdConj_involutive] at hsk
    have hquat : cdSub (cdSub (cdMul y x) (cdMul x y)) (cdMul x (cdConj y)) =
                 cdNeg (cdMul (cdConj y) x) := by
      rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
      rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
      dsimp only [cdMul, cdConj, cdSub, cdAdd, cdNeg]
      exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))
    have hmul_p : cdMul (cdMul (cdMul X t.p) (cdMul Y t.p)) t.p =
                  cdMul (cdNeg (qFrame t.u t.v (cdMul (cdConj y) x))) t.p := by
      have hA : cdMul (cdMul (cdMul X t.p) (cdMul Y t.p)) t.p =
                cdSub (cdSub (cdMul (qFrame t.u t.v (cdMul y x)) t.p)
                             (cdMul (qFrame t.u t.v (cdMul x y)) t.p))
                      (cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p) := by
        rw [cdSub_eq_add_neg, cdNeg_neg, cdNeg_sub, cdSub_eq_add_neg, cdNeg_neg,
            cdAdd_comm (cdNeg (cdMul (qFrame t.u t.v (cdMul x y)) t.p))] at hsk
        have hstep := congrArg (fun w => cdAdd w (cdNeg (cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p))) hsk
        rw [cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right] at hstep
        rw [hstep, cdSub_eq_add_neg, cdSub_eq_add_neg]
      rw [hA, ← cdMul_sub_left, ← cdMul_sub_left]
      have hqSub : ∀ a b : CD R 2, cdSub (qFrame t.u t.v a) (qFrame t.u t.v b) =
                   qFrame t.u t.v (cdSub a b) := by
        intro a b; rw [cdSub_eq_add_neg, cdSub_eq_add_neg, qFrame_add, qFrame_neg]
      rw [hqSub, hqSub, hquat, qFrame_neg]
    have hcancel := congrArg (fun w => cdMul w (cdConj t.p)) hmul_p
    rw [cd3_mul_conj_right, cd3_mul_conj_right, t.hpUnit, cdScale_one, cdScale_one] at hcancel
    exact hcancel
  exact ⟨hRule1, hRule2, hRule3⟩

/-- **Main Construction Theorem (`BasicTriple → Aut(O)`):**
    For EVERY basic triple `t : BasicTriple R` over ANY commutative ring `R`,
    `tripleFrameMap t` is an exact octonion algebra homomorphism preserving
    `1`, `+`, `scale`, `*`, and sending `(o1, o2, o4) ↦ (t.u, t.v, t.p)`! -/
theorem tripleFrameMap_hom {R : Type} [CommRing R] (t : BasicTriple R) :
    tripleFrameMap t cdOne = cdOne ∧
    (∀ x y, tripleFrameMap t (cdAdd x y) = cdAdd (tripleFrameMap t x) (tripleFrameMap t y)) ∧
    (∀ x y, tripleFrameMap t (cdMul x y) = cdMul (tripleFrameMap t x) (tripleFrameMap t y)) ∧
    tripleFrameMap t o1 = t.u ∧
    tripleFrameMap t o2 = t.v ∧
    tripleFrameMap t o4 = t.p := by
  have ⟨hR1, hR2, hR3⟩ := basicTriple_cd_rules t
  have hq0 : qFrame t.u t.v cdZero = cdZero := by
    change cdAdd (cdAdd (cdScale (0 : R) cdOne) (cdScale (0 : R) t.u))
                 (cdAdd (cdScale (0 : R) t.v)   (cdScale (0 : R) (cdMul t.u t.v))) = cdZero
    rw [cdScale_zero, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_left, cdAdd_zero_left]
  have hq1 : qFrame t.u t.v q1 = cdOne := by
    dsimp only [qFrame, q1]
    rw [cdScale_one, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_right, cdAdd_zero_left, cdAdd_zero_right]
  have hqI : qFrame t.u t.v qI = t.u := by
    dsimp only [qFrame, qI]
    rw [cdScale_zero, cdScale_one, cdScale_zero, cdScale_zero,
        cdAdd_zero_left, cdAdd_zero_left, cdAdd_zero_right]
  have hqJ : qFrame t.u t.v qJ = t.v := by
    dsimp only [qFrame, qJ]
    rw [cdScale_zero, cdScale_zero, cdScale_one, cdScale_zero,
        cdAdd_zero_left, cdAdd_zero_right, cdAdd_zero_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cdAdd (qFrame t.u t.v q1) (cdMul (qFrame t.u t.v cdZero) t.p) = cdOne
    rw [hq1, hq0, cdMul_zero_left, cdAdd_zero_right]
  · intro (a, b) (c, d)
    change cdAdd (qFrame t.u t.v (cdAdd a c)) (cdMul (qFrame t.u t.v (cdAdd b d)) t.p) =
           cdAdd (cdAdd (qFrame t.u t.v a) (cdMul (qFrame t.u t.v b) t.p))
                 (cdAdd (qFrame t.u t.v c) (cdMul (qFrame t.u t.v d) t.p))
    rw [qFrame_add, qFrame_add, cdMul_add_left]
    exact cdAdd_four_swap _ _ _ _
  · intro (a, b) (c, d)
    change cdAdd (qFrame t.u t.v (cdSub (cdMul a c) (cdMul (cdConj d) b)))
                 (cdMul (qFrame t.u t.v (cdAdd (cdMul d a) (cdMul b (cdConj c)))) t.p) =
           cdMul (cdAdd (qFrame t.u t.v a) (cdMul (qFrame t.u t.v b) t.p))
                 (cdAdd (qFrame t.u t.v c) (cdMul (qFrame t.u t.v d) t.p))
    rw [cdMul_add_left, cdMul_add_right, cdMul_add_right,
        qFrame_mul t.u t.v t.huRe t.hvRe t.huUnit t.hvUnit t.huvOrth,
        hR1 a d, hR2 b c, hR3 b d]
    have hqSub : ∀ p q : CD R 2, cdSub (qFrame t.u t.v p) (qFrame t.u t.v q) =
                 qFrame t.u t.v (cdSub p q) := by
      intro p q; rw [cdSub_eq_add_neg, cdSub_eq_add_neg, qFrame_add, qFrame_neg]
    rw [qFrame_add, cdMul_add_left, ← hqSub, cdSub_eq_add_neg]
    rw [cdAdd_comm (cdMul (qFrame t.u t.v (cdMul b (cdConj c))) t.p) (cdNeg (qFrame t.u t.v (cdMul (cdConj d) b)))]
    rw [cdAdd_four_swap]
  · change cdAdd (qFrame t.u t.v qI) (cdMul (qFrame t.u t.v cdZero) t.p) = t.u
    rw [hqI, hq0, cdMul_zero_left, cdAdd_zero_right]
  · change cdAdd (qFrame t.u t.v qJ) (cdMul (qFrame t.u t.v cdZero) t.p) = t.v
    rw [hqJ, hq0, cdMul_zero_left, cdAdd_zero_right]
  · change cdAdd (qFrame t.u t.v cdZero) (cdMul (qFrame t.u t.v q1) t.p) = t.p
    rw [hq0, hq1, cdMul_one_left, cdAdd_zero_left]

/-- **Octonion Automorphism (`G₂`):** A bijective additive, multiplicative, unital
    map `CD R 3 → CD R 3` preserving scaling (and with inverse `inv`). -/
structure OctonionAut (R : Type) [CommRing R] where
  toFun : CD R 3 → CD R 3
  invFun : CD R 3 → CD R 3
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_one : toFun cdOne = cdOne
  map_add : ∀ x y, toFun (cdAdd x y) = cdAdd (toFun x) (toFun y)
  map_scale : ∀ s x, toFun (cdScale s x) = cdScale s (toFun x)
  map_mul : ∀ x y, toFun (cdMul x y) = cdMul (toFun x) (toFun y)

private theorem oct_basis_decomp0 {R : Type} [CommRing R] (x0 x1 x2 x3 x4 x5 x6 x7 : R) :
    ((((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) : CD R 3) =
    cdAdd (cdAdd (cdAdd (cdScale x0 cdOne) (cdScale x1 o1))
                 (cdAdd (cdScale x2 o2) (cdScale x3 o3)))
          (cdAdd (cdAdd (cdScale x4 o4) (cdScale x5 o5))
                 (cdAdd (cdScale x6 o6) (cdScale x7 o7))) := by
  dsimp only [o1, o2, o3, o4, o5, o6, o7, q1, qI, qJ, qK, cdOne, cdZero, cdScale, cdAdd]
  exact Prod.ext
    (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))
    (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))

private theorem oct_prod_rules0 {R : Type} [CommRing R] :
    (o3 : CD R 3) = cdMul o1 o2 ∧
    (o5 : CD R 3) = cdMul o1 o4 ∧
    (o6 : CD R 3) = cdMul o2 o4 ∧
    (o7 : CD R 3) = cdMul o3 o4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [o1, o2, o3, o4, o5, o6, o7, q1, qI, qJ, qK, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero];
     exact Prod.ext
       (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))
       (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))))

/-- **Uniqueness of Octonion Automorphisms (`G₂` rigidity):**
    Because `{o1, o2, o4}` generates the entire 8D basis `{1, o1, o2, o1*o2, o4, o1*o4, o2*o4, (o1*o2)*o4}`,
    any two octonion automorphisms agreeing on `(o1, o2, o4)` are IDENTICAL everywhere! -/
theorem octonionAut_ext_on_triple {R : Type} [CommRing R] (φ ψ : OctonionAut R)
    (h1 : φ.toFun o1 = ψ.toFun o1)
    (h2 : φ.toFun o2 = ψ.toFun o2)
    (h4 : φ.toFun o4 = ψ.toFun o4) :
    ∀ x : CD R 3, φ.toFun x = ψ.toFun x := by
  have ⟨ho3, ho5, ho6, ho7⟩ := oct_prod_rules0 (R := R)
  have h3 : φ.toFun o3 = ψ.toFun o3 := by rw [ho3, φ.map_mul, ψ.map_mul, h1, h2]
  have h5 : φ.toFun o5 = ψ.toFun o5 := by rw [ho5, φ.map_mul, ψ.map_mul, h1, h4]
  have h6 : φ.toFun o6 = ψ.toFun o6 := by rw [ho6, φ.map_mul, ψ.map_mul, h2, h4]
  have h7 : φ.toFun o7 = ψ.toFun o7 := by rw [ho7, φ.map_mul, ψ.map_mul, h3, h4]
  intro ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rw [oct_basis_decomp0 x0 x1 x2 x3 x4 x5 x6 x7]
  repeat (first | rw [φ.map_add] | rw [ψ.map_add] | rw [φ.map_scale] | rw [ψ.map_scale])
  rw [φ.map_one, ψ.map_one, h1, h2, h3, h4, h5, h6, h7]

/-- **Automatic Metric Preservation of `G₂` (`Int`):**
    Every bijective octonion algebra automorphism `φ : OctonionAut Int`
    AUTOMATICALLY preserves real part `cdRe`, squared norm `cdNormSq`, and
    inner product `cdDot` (proved directly from the quadratic equation
    `x² = (2 Re x) x - ‖x‖² · 1`!). -/
theorem octonionAut_preserves_re_and_normSq_int (φ : OctonionAut Int) (x : CD Int 3) :
    cdRe (φ.toFun x) = cdRe x ∧ cdNormSq (φ.toFun x) = cdNormSq x := by
  if hsc : x = cdScale (cdRe x) cdOne then
    have hfx : φ.toFun x = cdScale (cdRe x) cdOne :=
      (congrArg φ.toFun hsc).trans (by rw [φ.map_scale, φ.map_one])
    rw [hfx]
    have h1 : cdRe (cdScale (cdRe x) (cdOne : CD Int 3)) = cdRe x := by
      dsimp only [cdScale, cdOne, cdRe]; ring0
    have h2 : cdNormSq (cdScale (cdRe x) (cdOne : CD Int 3)) = cdNormSq x :=
      congrArg cdNormSq hsc.symm
    exact ⟨h1, h2⟩
  else
    generalize hydef : φ.toFun x = y
    have hy_not_sc : ∀ c : Int, y ≠ cdScale c cdOne := by
      intro c heq
      have h1 := congrArg φ.invFun (hydef.trans heq)
      rw [φ.left_inv] at h1
      have hinv_sc : φ.invFun (cdScale c cdOne) = cdScale c cdOne := by
        have h := congrArg φ.invFun (by rw [φ.map_scale, φ.map_one] : φ.toFun (cdScale c cdOne) = cdScale c cdOne)
        rw [φ.left_inv] at h; exact h.symm
      rw [hinv_sc] at h1
      have hre : cdRe x = c := by
        rw [h1]; dsimp only [cdScale, cdOne, cdRe]; ring0
      rw [hre] at hsc; exact hsc h1
    have hq1 : cdMul y y = cdSub (cdScale (2 * cdRe x) y) (cdScale (cdNormSq x) cdOne) := by
      have h := congrArg φ.toFun (cd3_quadratic x)
      have hmap_sub : ∀ a b, φ.toFun (cdSub a b) = cdSub (φ.toFun a) (φ.toFun b) := by
        intro a b
        have h0 : φ.toFun cdZero = cdZero := by
          have hz := φ.map_scale 0 cdOne
          rw [cdScale_zero, cdScale_zero] at hz; exact hz
        have hneg : φ.toFun (cdNeg b) = cdNeg (φ.toFun b) := by
          have ha := φ.map_add b (cdNeg b)
          rw [cdAdd_neg_cancel, h0] at ha
          have hs := congrArg (fun w => cdAdd (cdNeg (φ.toFun b)) w) ha.symm
          rw [cdAdd_zero_right, ← cdAdd_assoc, cdAdd_comm (cdNeg (φ.toFun b)),
              cdAdd_neg_cancel, cdAdd_zero_left] at hs
          exact hs
        rw [cdSub_eq_add_neg, cdSub_eq_add_neg, φ.map_add, hneg]
      rw [φ.map_mul, hmap_sub, φ.map_scale, φ.map_scale, φ.map_one, hydef] at h
      exact h
    have hq2 : cdMul y y = cdSub (cdScale (2 * cdRe y) y) (cdScale (cdNormSq y) cdOne) :=
      cd3_quadratic y
    have hdiff : cdSub (cdScale (2 * cdRe x) y) (cdScale (cdNormSq x) cdOne) =
                 cdSub (cdScale (2 * cdRe y) y) (cdScale (cdNormSq y) cdOne) :=
      hq1.symm.trans hq2
    rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
    have hyne : y1 ≠ 0 ∨ y2 ≠ 0 ∨ y3 ≠ 0 ∨ y4 ≠ 0 ∨ y5 ≠ 0 ∨ y6 ≠ 0 ∨ y7 ≠ 0 := by
      if h1 : y1 = 0 then
        if h2 : y2 = 0 then
          if h3 : y3 = 0 then
            if h4 : y4 = 0 then
              if h5 : y5 = 0 then
                if h6 : y6 = 0 then
                  if h7 : y7 = 0 then
                    exfalso
                    apply hy_not_sc y0
                    rw [h1, h2, h3, h4, h5, h6, h7]
                    dsimp only [cdScale, cdOne, cdZero]
                    exact Prod.ext
                      (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))
                      (Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))
                  else exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
                else exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
              else exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            else exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          else exact Or.inr (Or.inr (Or.inl h3))
        else exact Or.inr (Or.inl h2)
      else exact Or.inl h1
    have hd_l := congrArg Prod.fst hdiff
    have hd_r := congrArg Prod.snd hdiff
    have hd_ll := congrArg Prod.fst hd_l
    have hd_lr := congrArg Prod.snd hd_l
    have hd_rl := congrArg Prod.fst hd_r
    have hd_rr := congrArg Prod.snd hd_r
    have hmul0 : ∀ (b : Int),
        (2 * cdRe x) * b - cdNormSq x * 0 =
        (2 * y0) * b - cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) * 0 →
        b ≠ 0 → y0 = cdRe x := by
      intro b heq hb
      have hfac : (cdRe x - y0 + (cdRe x - y0)) * b = 0 := by
        have h1 : (cdRe x - y0 + (cdRe x - y0)) * b =
            ((2 * cdRe x) * b - cdNormSq x * 0) -
            ((2 * y0) * b - cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) * 0) := by ring0
        rw [h1, heq]; ring0
      cases int_mul_eq_zero hfac with
      | inl h0 => exact (r_sub_eq_zero_iff (int_add_self_eq_zero _ h0)).symm
      | inr h0 => exact False.elim (hb h0)
    have hre_eq : y0 = cdRe x := by
      rcases hyne with h | h | h | h | h | h | h
      · exact hmul0 y1 (congrArg Prod.snd hd_ll) h
      · exact hmul0 y2 (congrArg Prod.fst hd_lr) h
      · exact hmul0 y3 (congrArg Prod.snd hd_lr) h
      · exact hmul0 y4 (congrArg Prod.fst hd_rl) h
      · exact hmul0 y5 (congrArg Prod.snd hd_rl) h
      · exact hmul0 y6 (congrArg Prod.fst hd_rr) h
      · exact hmul0 y7 (congrArg Prod.snd hd_rr) h
    have hnorm_eq : cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) = cdNormSq x := by
      have h0 : 2 * cdRe x * y0 - cdNormSq x * 1 =
                2 * y0 * y0 - cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) * 1 :=
        congrArg Prod.fst hd_ll
      rw [← hre_eq] at h0
      have hsub : cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) - cdNormSq x =
          (2 * y0 * y0 - cdNormSq x * 1) -
          (2 * y0 * y0 - cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) * 1) := by ring0
      rw [h0] at hsub
      have hz : cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) - cdNormSq x = 0 := by
        rw [hsub]; ring0
      exact r_sub_eq_zero_iff hz
    exact ⟨hre_eq, hnorm_eq⟩

theorem octonionAut_preserves_dot_int (φ : OctonionAut Int) (x y : CD Int 3) :
    cdDot (φ.toFun x) (φ.toFun y) = cdDot x y := by
  have h1 := (octonionAut_preserves_re_and_normSq_int φ (cdAdd x y)).2
  have h2 := (octonionAut_preserves_re_and_normSq_int φ x).2
  have h3 := (octonionAut_preserves_re_and_normSq_int φ y).2
  rw [φ.map_add, cdNormSq_add_polar0, cdNormSq_add_polar0, h2, h3] at h1
  have htwo : (cdDot (φ.toFun x) (φ.toFun y) - cdDot x y) +
              (cdDot (φ.toFun x) (φ.toFun y) - cdDot x y) =
      (cdNormSq x + cdNormSq y + 2 * cdDot (φ.toFun x) (φ.toFun y)) -
      (cdNormSq x + cdNormSq y + 2 * cdDot x y) := by ring0
  rw [h1] at htwo
  have hz : (cdDot (φ.toFun x) (φ.toFun y) - cdDot x y) +
            (cdDot (φ.toFun x) (φ.toFun y) - cdDot x y) = 0 := by
    rw [htwo]; ring0
  exact r_sub_eq_zero_iff (int_add_self_eq_zero _ hz)

/-- Every `G₂` automorphism `φ : OctonionAut Int` extracts a canonical `BasicTriple Int`
    by evaluating on `(o1, o2, o4)`. -/
def autToTripleInt (φ : OctonionAut Int) : BasicTriple Int where
  u := φ.toFun o1
  v := φ.toFun o2
  p := φ.toFun o4
  huRe := (octonionAut_preserves_re_and_normSq_int φ o1).1
  hvRe := (octonionAut_preserves_re_and_normSq_int φ o2).1
  hpRe := (octonionAut_preserves_re_and_normSq_int φ o4).1
  huUnit := (octonionAut_preserves_re_and_normSq_int φ o1).2
  hvUnit := (octonionAut_preserves_re_and_normSq_int φ o2).2
  hpUnit := (octonionAut_preserves_re_and_normSq_int φ o4).2
  huvOrth := octonionAut_preserves_dot_int φ o1 o2
  hupOrth := octonionAut_preserves_dot_int φ o1 o4
  hvpOrth := octonionAut_preserves_dot_int φ o2 o4
  huvpOrth := by
    rw [← φ.map_mul]
    exact octonionAut_preserves_dot_int φ (cdMul o1 o2) o4

/-- **Headline `G₂` Equivalence Theorem ("The zeroes of 16D ARE the symmetries of 8D"):**
    1. Every `G₂` octonion automorphism `φ : OctonionAut Int` maps uniquely to a
       16D normalized zero-divisor pair `tripleToZD (autToTripleInt φ)`.
    2. This map `OctonionAut Int → UnitZDPair Int` is strictly INJECTIVE
       (different `G₂` symmetries yield different 16D zero-divisor pairs).
    3. Every 16D zero-divisor pair `z : UnitZDPair Int` canonically constructs
       the exact octonion algebra homomorphism `tripleFrameMap (zdToTripleInt z)`
       sending `(o1, o2, o4) ↦ (z.u, z.v, z.p)`, and agrees identically with
       any `φ : OctonionAut Int` matching `z` (`tripleFrameMap (autToTripleInt φ) = φ.toFun`)! -/
theorem g2_sedenion_zd_correspondence_int :
    -- (1) Injectivity of `G₂ ↪ UnitZDPair`
    (∀ φ ψ : OctonionAut Int,
      tripleToZD (autToTripleInt φ) = tripleToZD (autToTripleInt ψ) →
      ∀ x, φ.toFun x = ψ.toFun x) ∧
    -- (2) Reconstruction of `φ` from its 16D zero-divisor pair
    (∀ φ : OctonionAut Int, ∀ x : CD Int 3,
      tripleFrameMap (zdToTripleInt (tripleToZD (autToTripleInt φ))) x = φ.toFun x) ∧
    -- (3) Every 16D zero-divisor pair `z` builds an exact `O`-algebra homomorphism
    --     recovering `(z.u, z.v, z.p)` from `(o1, o2, o4)`
    (∀ z : UnitZDPair Int,
      let F := tripleFrameMap (zdToTripleInt z)
      F cdOne = cdOne ∧
      (∀ x y, F (cdAdd x y) = cdAdd (F x) (F y)) ∧
      (∀ x y, F (cdMul x y) = cdMul (F x) (F y)) ∧
      F o1 = z.u ∧ F o2 = z.v ∧ F o4 = z.p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ heq
    have htr : autToTripleInt φ = autToTripleInt ψ := by
      have h := congrArg zdToTripleInt heq
      rw [triple_zd_bijection_int.1, triple_zd_bijection_int.1] at h
      exact h
    have hu : φ.toFun o1 = ψ.toFun o1 := congrArg BasicTriple.u htr
    have hv : φ.toFun o2 = ψ.toFun o2 := congrArg BasicTriple.v htr
    have hp : φ.toFun o4 = ψ.toFun o4 := congrArg BasicTriple.p htr
    exact octonionAut_ext_on_triple φ ψ hu hv hp
  · intro φ x
    rw [triple_zd_bijection_int.1]
    have ⟨h1, hadd, hmul, ho1, ho2, ho4⟩ := tripleFrameMap_hom (autToTripleInt φ)
    have hscale : ∀ (s : Int) (w : CD Int 3),
        tripleFrameMap (autToTripleInt φ) (cdScale s w) =
          cdScale s (tripleFrameMap (autToTripleInt φ) w) := by
      intro s (a, b)
      change cdAdd (qFrame (autToTripleInt φ).u (autToTripleInt φ).v (cdScale s a))
                   (cdMul (qFrame (autToTripleInt φ).u (autToTripleInt φ).v (cdScale s b)) (autToTripleInt φ).p) =
             cdScale s (cdAdd (qFrame (autToTripleInt φ).u (autToTripleInt φ).v a)
                              (cdMul (qFrame (autToTripleInt φ).u (autToTripleInt φ).v b) (autToTripleInt φ).p))
      rw [qFrame_scale, qFrame_scale, cdMul_scale_left, cdScale_add_right]
    have ho3 : (o3 : CD Int 3) = cdMul o1 o2 := rfl
    have ho5 : (o5 : CD Int 3) = cdMul o1 o4 := rfl
    have ho6 : (o6 : CD Int 3) = cdMul o2 o4 := rfl
    have ho7 : (o7 : CD Int 3) = cdMul o3 o4 := rfl
    have h3 : tripleFrameMap (autToTripleInt φ) o3 = φ.toFun o3 := by
      rw [ho3, hmul, φ.map_mul, ho1, ho2]; rfl
    have h5 : tripleFrameMap (autToTripleInt φ) o5 = φ.toFun o5 := by
      rw [ho5, hmul, φ.map_mul, ho1, ho4]; rfl
    have h6 : tripleFrameMap (autToTripleInt φ) o6 = φ.toFun o6 := by
      rw [ho6, hmul, φ.map_mul, ho2, ho4]; rfl
    have h7 : tripleFrameMap (autToTripleInt φ) o7 = φ.toFun o7 := by
      rw [ho7, hmul, φ.map_mul, h3, ho4]; rfl
    rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
    rw [oct_basis_decomp0 x0 x1 x2 x3 x4 x5 x6 x7]
    repeat (first | rw [hadd] | rw [φ.map_add] | rw [hscale] | rw [φ.map_scale])
    rw [h1, φ.map_one, ho1, ho2, h3, ho4, h5, h6, h7]
    rfl
  · intro z
    exact tripleFrameMap_hom (zdToTripleInt z)

/-! ## 3. Concrete Projections of Mathematics from the Generator -/

/-! ### Projection 1: Boolean Logic & Bits inside `S⁰ ⊂ CD Int 0` -/

/-- Exact embedding of bits `Bool` onto the unit 0-sphere `S⁰ = {+1, -1} ⊂ CD Int 0`
    via `b ↦ (-1)^b` (`false ↦ +1`, `true ↦ -1`), turning `XOR` into multiplication
    and `NOT` into negation. -/
def boolToSign : Bool → CD Int 0
  | false => 1
  | true  => -1

theorem boolToSign_unit (b : Bool) : cdNormSq (boolToSign b) = 1 := by
  cases b <;> rfl

theorem boolToSign_not (b : Bool) : boolToSign (!b) = cdNeg (boolToSign b) := by
  cases b <;> rfl

theorem boolToSign_xor (a b : Bool) :
    boolToSign (xor a b) = cdMul (boolToSign a) (boolToSign b) := by
  cases a <;> cases b <;> rfl

theorem boolToSign_injective {a b : Bool} (h : boolToSign a = boolToSign b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-! ### Projection 2: Exact Arithmetic Embedding (`R ↪ CD R n` at every level `n`) -/

/-- Embed any scalar `r : R` (including `Nat → Int → Rat → Real`) into `CD R n`. -/
def scalarToCD {R : Type} [CommRing R] : {n : Nat} → R → CD R n
  | 0,     r => r
  | _ + 1, r => (scalarToCD r, cdZero)

theorem scalarToCD_add {R : Type} [CommRing R] : {n : Nat} → (a b : R) →
    scalarToCD (n := n) (a + b) = cdAdd (scalarToCD a) (scalarToCD b)
  | 0, _, _ => rfl
  | _ + 1, a, b => Prod.ext (scalarToCD_add a b) (cdAdd_zero_left cdZero).symm

theorem scalarToCD_mul {R : Type} [CommRing R] : {n : Nat} → (a b : R) →
    scalarToCD (n := n) (a * b) = cdMul (scalarToCD a) (scalarToCD b)
  | 0, _, _ => rfl
  | _ + 1, a, b => by
      apply Prod.ext
      · change scalarToCD (a * b) = cdSub (cdMul (scalarToCD a) (scalarToCD b)) (cdMul (cdConj cdZero) cdZero)
        rw [scalarToCD_mul a b, cdConj_zero, cdMul_zero_left, cdSub_zero_right]
      · change cdZero = cdAdd (cdMul cdZero (scalarToCD a)) (cdMul cdZero (cdConj (scalarToCD b)))
        rw [cdMul_zero_left, cdMul_zero_left, cdAdd_zero_left]

theorem scalarToCD_re {R : Type} [CommRing R] : {n : Nat} → (r : R) →
    cdRe (scalarToCD (n := n) r) = r
  | 0,     _ => rfl
  | m + 1, r => scalarToCD_re (n := m) r

theorem scalarToCD_injective {R : Type} [CommRing R] {n : Nat} {a b : R}
    (h : scalarToCD (n := n) a = scalarToCD (n := n) b) : a = b := by
  have hre := congrArg (cdRe (n := n)) h
  rw [scalarToCD_re, scalarToCD_re] at hre
  exact hre

/-! ### Projection 3: Clifford Algebra `Cl(0, 2) ≅ CD R 2` and Spin(3) Double Cover `S³ → SO(3)` -/

/-- Exact Clifford algebra relations `e₁² = e₂² = -1`, `e₁e₂ + e₂e₁ = 0` inside `CD R 2`. -/
theorem clifford_cl02_relations {R : Type} [CommRing R] :
    cdMul (qI : CD R 2) qI = cdNeg cdOne ∧
    cdMul (qJ : CD R 2) qJ = cdNeg cdOne ∧
    cdAdd (cdMul (qI : CD R 2) qJ) (cdMul qJ qI) = cdZero := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [qI, qJ, cdOne, cdZero, cdMul, cdConj, cdNeg, cdAdd, cdSub];
     exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0)))

private def octUnit {R : Type} [CommRing R] : Nat → CD R 3
  | 0 => o1
  | n + 1 => match n with
    | 0 => o2
    | n + 1 => match n with
      | 0 => o3
      | n + 1 => match n with
        | 0 => o4
        | n + 1 => match n with
          | 0 => o5
          | n + 1 => match n with
            | 0 => o6
            | _ + 1 => o7

/-- The 7 imaginary octonion units `o1..o7` acting by left multiplication on `CD R 3`. -/
def octLeftOp {R : Type} [CommRing R] (i : Fin 7) (x : CD R 3) : CD R 3 :=
  cdMul (octUnit i.val) x

private theorem octUnit_re0 {R : Type} [CommRing R] (i : Fin 7) :
    cdRe (octUnit (R := R) i.val) = 0 := by
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v =>
                  exact False.elim (Nat.not_lt_zero v
                    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                    (Nat.lt_of_succ_lt_succ hv))))))))

private theorem octUnit_normSq0 {R : Type} [CommRing R] (i : Fin 7) :
    cdNormSq (octUnit (R := R) i.val) = 1 := by
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => dsimp only [octUnit, o1, qI, cdNormSq, cdZero]; ring0
  | succ v => cases v with
    | zero => dsimp only [octUnit, o2, qJ, cdNormSq, cdZero]; ring0
    | succ v => cases v with
      | zero => dsimp only [octUnit, o3, qK, cdNormSq, cdZero]; ring0
      | succ v => cases v with
        | zero => dsimp only [octUnit, o4, q1, cdNormSq, cdZero]; ring0
        | succ v => cases v with
          | zero => dsimp only [octUnit, o5, qI, cdNormSq, cdZero]; ring0
          | succ v => cases v with
            | zero => dsimp only [octUnit, o6, qJ, cdNormSq, cdZero]; ring0
            | succ v => cases v with
              | zero => dsimp only [octUnit, o7, qK, cdNormSq, cdZero]; ring0
              | succ v =>
                  exact False.elim (Nat.not_lt_zero v
                    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                    (Nat.lt_of_succ_lt_succ hv))))))))

private theorem octUnit_orth0 {R : Type} [CommRing R] (i j : Fin 7) (hne : i ≠ j) :
    cdDot (octUnit (R := R) i.val) (octUnit j.val) = 0 := by
  have hneV : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  rcases i with ⟨u, hu⟩; rcases j with ⟨v, hv⟩
  dsimp only at hneV ⊢
  have hbound : ∀ {n : Nat}, n + 7 < 7 → False := by
    intro n h
    exact Nat.not_lt_zero n
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ h)))))))
  cases u with
  | zero => cases v with
    | zero => exact False.elim (hneV rfl)
    | succ v => cases v with
      | zero => dsimp only [octUnit, o1, o2, qI, qJ, cdDot, cdZero]; ring0
      | succ v => cases v with
        | zero => dsimp only [octUnit, o1, o3, qI, qK, cdDot, cdZero]; ring0
        | succ v => cases v with
          | zero => dsimp only [octUnit, o1, o4, q1, qI, cdDot, cdZero]; ring0
          | succ v => cases v with
            | zero => dsimp only [octUnit, o1, o5, qI, cdDot, cdZero]; ring0
            | succ v => cases v with
              | zero => dsimp only [octUnit, o1, o6, qI, qJ, cdDot, cdZero]; ring0
              | succ v => cases v with
                | zero => dsimp only [octUnit, o1, o7, qI, qK, cdDot, cdZero]; ring0
                | succ _ => exact False.elim (hbound hv)
  | succ u => cases u with
    | zero => cases v with
      | zero => dsimp only [octUnit, o2, o1, qJ, qI, cdDot, cdZero]; ring0
      | succ v => cases v with
        | zero => exact False.elim (hneV rfl)
        | succ v => cases v with
          | zero => dsimp only [octUnit, o2, o3, qJ, qK, cdDot, cdZero]; ring0
          | succ v => cases v with
            | zero => dsimp only [octUnit, o2, o4, q1, qJ, cdDot, cdZero]; ring0
            | succ v => cases v with
              | zero => dsimp only [octUnit, o2, o5, qJ, qI, cdDot, cdZero]; ring0
              | succ v => cases v with
                | zero => dsimp only [octUnit, o2, o6, qJ, cdDot, cdZero]; ring0
                | succ v => cases v with
                  | zero => dsimp only [octUnit, o2, o7, qJ, qK, cdDot, cdZero]; ring0
                  | succ _ => exact False.elim (hbound hv)
    | succ u => cases u with
      | zero => cases v with
        | zero => dsimp only [octUnit, o3, o1, qK, qI, cdDot, cdZero]; ring0
        | succ v => cases v with
          | zero => dsimp only [octUnit, o3, o2, qK, qJ, cdDot, cdZero]; ring0
          | succ v => cases v with
            | zero => exact False.elim (hneV rfl)
            | succ v => cases v with
              | zero => dsimp only [octUnit, o3, o4, q1, qK, cdDot, cdZero]; ring0
              | succ v => cases v with
                | zero => dsimp only [octUnit, o3, o5, qK, qI, cdDot, cdZero]; ring0
                | succ v => cases v with
                  | zero => dsimp only [octUnit, o3, o6, qK, qJ, cdDot, cdZero]; ring0
                  | succ v => cases v with
                    | zero => dsimp only [octUnit, o3, o7, qK, cdDot, cdZero]; ring0
                    | succ _ => exact False.elim (hbound hv)
      | succ u => cases u with
        | zero => cases v with
          | zero => dsimp only [octUnit, o4, o1, q1, qI, cdDot, cdZero]; ring0
          | succ v => cases v with
            | zero => dsimp only [octUnit, o4, o2, q1, qJ, cdDot, cdZero]; ring0
            | succ v => cases v with
              | zero => dsimp only [octUnit, o4, o3, q1, qK, cdDot, cdZero]; ring0
              | succ v => cases v with
                | zero => exact False.elim (hneV rfl)
                | succ v => cases v with
                  | zero => dsimp only [octUnit, o4, o5, q1, qI, cdDot, cdZero]; ring0
                  | succ v => cases v with
                    | zero => dsimp only [octUnit, o4, o6, q1, qJ, cdDot, cdZero]; ring0
                    | succ v => cases v with
                      | zero => dsimp only [octUnit, o4, o7, q1, qK, cdDot, cdZero]; ring0
                      | succ _ => exact False.elim (hbound hv)
        | succ u => cases u with
          | zero => cases v with
            | zero => dsimp only [octUnit, o5, o1, qI, cdDot, cdZero]; ring0
            | succ v => cases v with
              | zero => dsimp only [octUnit, o5, o2, qI, qJ, cdDot, cdZero]; ring0
              | succ v => cases v with
                | zero => dsimp only [octUnit, o5, o3, qI, qK, cdDot, cdZero]; ring0
                | succ v => cases v with
                  | zero => dsimp only [octUnit, o5, o4, qI, q1, cdDot, cdZero]; ring0
                  | succ v => cases v with
                    | zero => exact False.elim (hneV rfl)
                    | succ v => cases v with
                      | zero => dsimp only [octUnit, o5, o6, qI, qJ, cdDot, cdZero]; ring0
                      | succ v => cases v with
                        | zero => dsimp only [octUnit, o5, o7, qI, qK, cdDot, cdZero]; ring0
                        | succ _ => exact False.elim (hbound hv)
          | succ u => cases u with
            | zero => cases v with
              | zero => dsimp only [octUnit, o6, o1, qJ, qI, cdDot, cdZero]; ring0
              | succ v => cases v with
                | zero => dsimp only [octUnit, o6, o2, qJ, cdDot, cdZero]; ring0
                | succ v => cases v with
                  | zero => dsimp only [octUnit, o6, o3, qJ, qK, cdDot, cdZero]; ring0
                  | succ v => cases v with
                    | zero => dsimp only [octUnit, o6, o4, qJ, q1, cdDot, cdZero]; ring0
                    | succ v => cases v with
                      | zero => dsimp only [octUnit, o6, o5, qJ, qI, cdDot, cdZero]; ring0
                      | succ v => cases v with
                        | zero => exact False.elim (hneV rfl)
                        | succ v => cases v with
                          | zero => dsimp only [octUnit, o6, o7, qJ, qK, cdDot, cdZero]; ring0
                          | succ _ => exact False.elim (hbound hv)
            | succ u => cases u with
              | zero => cases v with
                | zero => dsimp only [octUnit, o7, o1, qK, qI, cdDot, cdZero]; ring0
                | succ v => cases v with
                  | zero => dsimp only [octUnit, o7, o2, qK, qJ, cdDot, cdZero]; ring0
                  | succ v => cases v with
                    | zero => dsimp only [octUnit, o7, o3, qK, cdDot, cdZero]; ring0
                    | succ v => cases v with
                      | zero => dsimp only [octUnit, o7, o4, qK, q1, cdDot, cdZero]; ring0
                      | succ v => cases v with
                        | zero => dsimp only [octUnit, o7, o5, qK, qI, cdDot, cdZero]; ring0
                        | succ v => cases v with
                          | zero => dsimp only [octUnit, o7, o6, qK, qJ, cdDot, cdZero]; ring0
                          | succ v => cases v with
                            | zero => exact False.elim (hneV rfl)
                            | succ _ => exact False.elim (hbound hv)
              | succ _ => exact False.elim (hbound hu)

/-- **Clifford Algebra `Cl(0, 7)` Projection From Octonion Left Multiplication (`CD R 3`):**
    The 7 left-multiplication operators `L_{o1}, ..., L_{o7}` on `CD R 3` (`𝕆`) satisfy
    every `Cl(0, 7)` Clifford relation (`L_i² = -I`, `L_i L_j + L_j L_i = 0` for `i ≠ j`)
    and are orthogonal isometries (`‖L_i x‖² = ‖x‖²`) over ANY commutative ring `R`.
    By 8-fold Bott periodicity (`Cl(0, n + 8) ≅ Cl(0, n) ⊗ M₁₆(ℝ)`), every Clifford
    algebra `Cl(0, n)` projects from the left-multiplication operators of `CD_0..CD_3`. -/
theorem clifford_cl07_from_octonions {R : Type} [CommRing R] (x : CD R 3) :
    (∀ i : Fin 7, octLeftOp i (octLeftOp i x) = cdNeg x) ∧
    (∀ i j : Fin 7, i ≠ j → cdAdd (octLeftOp i (octLeftOp j x)) (octLeftOp j (octLeftOp i x)) = cdZero) ∧
    (∀ i : Fin 7, cdNormSq (octLeftOp i x) = cdNormSq x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [octLeftOp]
    rw [cd3_left_alt, cd3_imag_sq _ (octUnit_re0 i), octUnit_normSq0 i,
        cdScale_one, cdMul_neg_left, cdMul_one_left]
  · intro i j hne
    dsimp only [octLeftOp]
    let u := octUnit (R := R) i.val
    let v := octUnit (R := R) j.val
    have hpol := cd3_left_alt (cdAdd u v) x
    repeat (first | rw [cdMul_add_left] at hpol | rw [cdMul_add_right] at hpol
                  | rw [cd3_left_alt u x] at hpol | rw [cd3_left_alt v x] at hpol)
    have hLHS :
        cdAdd (cdAdd (cdMul (cdMul u u) x) (cdMul u (cdMul v x)))
              (cdAdd (cdMul v (cdMul u x)) (cdMul (cdMul v v) x)) =
        cdAdd (cdAdd (cdMul (cdMul u u) x) (cdMul (cdMul v v) x))
              (cdAdd (cdMul u (cdMul v x)) (cdMul v (cdMul u x))) := by
      rw [cdAdd_comm (cdMul v (cdMul u x)) (cdMul (cdMul v v) x)]
      exact cdAdd_four_swap _ _ _ _
    have hRHS :
        cdAdd (cdAdd (cdMul (cdMul u u) x) (cdMul (cdMul u v) x))
              (cdAdd (cdMul (cdMul v u) x) (cdMul (cdMul v v) x)) =
        cdAdd (cdAdd (cdMul (cdMul u u) x) (cdMul (cdMul v v) x))
              (cdAdd (cdMul (cdMul u v) x) (cdMul (cdMul v u) x)) := by
      rw [cdAdd_comm (cdMul (cdMul v u) x) (cdMul (cdMul v v) x)]
      exact cdAdd_four_swap _ _ _ _
    rw [hLHS, hRHS] at hpol
    have hcore := cdAdd_cancel_left0 hpol
    have hac : cdMul u v = cdNeg (cdMul v u) :=
      cd3_imag_anticomm u v (octUnit_re0 i) (octUnit_re0 j) (octUnit_orth0 i j hne)
    rw [hcore, ← cdMul_add_left, hac, cdAdd_comm, cdAdd_neg_cancel, cdMul_zero_left]
  · intro i
    dsimp only [octLeftOp]
    rw [cd3_normSq_mul, octUnit_normSq0 i]; ring0

/-- Spin(3) double-cover rotation of 3D space by a quaternion `q ∈ S³`: `v ↦ q v q̄`. -/
def spinAct {R : Type} [CommRing R] (q v : CD R 2) : CD R 2 :=
  cdMul (cdMul q v) (cdConj q)

/-- **Spin(3) → SO(3) Double Cover Theorem (over ANY ring `R`):**
    1. `spinAct q` preserves 3D pure imaginary space (`Re v = 0 → Re (q v q̄) = 0`)
    2. `spinAct q` preserves squared Euclidean length (`‖q v q̄‖² = ‖q‖⁴ ‖v‖²`, so exact `SO(3)` when `‖q‖² = 1`)
    3. `spinAct` is a group action (`spinAct (p*q) v = spinAct p (spinAct q v)`)
    4. Exact 2-to-1 double cover: `spinAct (-q) v = spinAct q v`! -/
theorem spin3_double_cover {R : Type} [CommRing R] (p q v : CD R 2) :
    (cdRe v = 0 → cdRe (spinAct q v) = 0) ∧
    cdNormSq (spinAct q v) = (cdNormSq q * cdNormSq q) * cdNormSq v ∧
    spinAct (cdMul p q) v = spinAct p (spinAct q v) ∧
    spinAct (cdNeg q) v = spinAct q v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv
    rcases q with ⟨⟨q0, q1⟩, ⟨q2, q3⟩⟩
    rcases v with ⟨⟨v0, v1⟩, ⟨v2, v3⟩⟩
    dsimp only [cdRe] at hv
    dsimp only [spinAct, cdRe, cdMul, cdConj, cdNeg, cdAdd, cdSub]
    rw [hv]; ring0
  · dsimp only [spinAct]
    rw [cd2_normSq_mul, cd2_normSq_mul, cdNormSq_conj]; ring0
  · dsimp only [spinAct]
    rw [cdConj_mul]; repeat rw [cd2_assoc]
  · dsimp only [spinAct]
    rw [cdConj_neg, cdMul_neg_left, cdMul_neg_right, cdMul_neg_left, cdNeg_neg]

/-- Lie commutator bracket `[x, y] = x y - y x` on `CD R 2` (`ℍ`). -/
def quatBracket {R : Type} [CommRing R] (x y : CD R 2) : CD R 2 :=
  cdSub (cdMul x y) (cdMul y x)

/-- **Lie Algebra `so(3) ≅ su(2)` Projection From `CD R 2`:**
    The commutator `[x, y] = xy - yx` is alternating, antisymmetric, closes inside
    3D pure imaginary space (`Re([x, y]) = 0`), satisfies the exact Jacobi identity,
    and reproduces the `so(3)` cyclic structure constants `[i, j] = 2k, [j, k] = 2i, [k, i] = 2j`. -/
theorem so3_lie_algebra_from_quaternions {R : Type} [CommRing R] (x y z : CD R 2) :
    quatBracket x x = cdZero ∧
    quatBracket x y = cdNeg (quatBracket y x) ∧
    cdRe (quatBracket x y) = 0 ∧
    cdAdd (cdAdd (quatBracket x (quatBracket y z)) (quatBracket y (quatBracket z x)))
          (quatBracket z (quatBracket x y)) = cdZero ∧
    quatBracket (qI : CD R 2) qJ = cdScale 2 qK ∧
    quatBracket (qJ : CD R 2) qK = cdScale 2 qI ∧
    quatBracket (qK : CD R 2) qI = cdScale 2 qJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cdSub_self (cdMul x x)
  · exact (cdNeg_sub (cdMul y x) (cdMul x y)).symm
  · rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
    rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
    dsimp only [quatBracket, cdRe, cdSub, cdAdd, cdMul, cdConj, cdNeg]; ring0
  · -- Jacobi identity from quaternion associativity `cd2_assoc` (zero 12-var expansion!)
    have hJ : ∀ a b c : CD R 2,
        quatBracket a (quatBracket b c) =
        cdAdd (cdAdd (cdMul a (cdMul b c)) (cdNeg (cdMul a (cdMul c b))))
              (cdAdd (cdNeg (cdMul b (cdMul c a))) (cdMul c (cdMul b a))) := by
      intro a b c
      dsimp only [quatBracket]
      rw [cdMul_sub_right, cdMul_sub_left, cdSub_eq_add_neg, cdSub_eq_add_neg,
          cdSub_eq_add_neg, cdNeg_add, cdNeg_neg, cd2_assoc, cd2_assoc]
    rw [hJ x y z, hJ y z x, hJ z x y]
    have h6 : ∀ (p1 p2 p3 p4 p5 p6 : CD R 2),
        cdAdd (cdAdd (cdAdd (cdAdd p1 (cdNeg p2)) (cdAdd (cdNeg p3) p4))
                     (cdAdd (cdAdd p3 (cdNeg p5)) (cdAdd (cdNeg p6) p2)))
              (cdAdd (cdAdd p6 (cdNeg p4)) (cdAdd (cdNeg p1) p5)) = cdZero := by
      intro p1 p2 p3 p4 p5 p6
      have h12 : cdAdd (cdAdd (cdAdd p1 (cdNeg p2)) (cdAdd (cdNeg p3) p4))
                       (cdAdd (cdAdd p3 (cdNeg p5)) (cdAdd (cdNeg p6) p2)) =
                 cdAdd (cdAdd p1 (cdNeg p5)) (cdAdd (cdNeg p6) p4) := by
        rw [cdAdd_comm (cdAdd p3 (cdNeg p5)) (cdAdd (cdNeg p6) p2),
            cdAdd_four_swap (cdAdd p1 (cdNeg p2)) (cdAdd (cdNeg p3) p4),
            cdAdd_four_swap p1 (cdNeg p2), cdAdd_comm (cdNeg p2) p2, cdAdd_neg_cancel, cdAdd_zero_right,
            cdAdd_four_swap (cdNeg p3) p4, cdAdd_comm (cdNeg p3) p3, cdAdd_neg_cancel, cdAdd_zero_left,
            cdAdd_comm p4 (cdNeg p5),
            cdAdd_four_swap p1 (cdNeg p6)]
      rw [h12, cdAdd_comm (cdAdd p6 (cdNeg p4)) (cdAdd (cdNeg p1) p5),
          cdAdd_four_swap (cdAdd p1 (cdNeg p5)),
          cdAdd_four_swap p1 (cdNeg p5), cdAdd_neg_cancel p1, cdAdd_comm (cdNeg p5) p5,
          cdAdd_neg_cancel, cdAdd_zero_left,
          cdAdd_four_swap (cdNeg p6) p4, cdAdd_comm (cdNeg p6) p6, cdAdd_neg_cancel,
          cdAdd_neg_cancel, cdAdd_zero_left, cdAdd_zero_left]
    exact h6 (cdMul x (cdMul y z)) (cdMul x (cdMul z y)) (cdMul y (cdMul z x))
             (cdMul z (cdMul y x)) (cdMul y (cdMul x z)) (cdMul z (cdMul x y))
  · dsimp only [quatBracket, qI, qJ, qK, cdSub, cdAdd, cdMul, cdConj, cdNeg, cdScale, cdZero]
    exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))
  · dsimp only [quatBracket, qI, qJ, qK, cdSub, cdAdd, cdMul, cdConj, cdNeg, cdScale, cdZero]
    exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))
  · dsimp only [quatBracket, qI, qJ, qK, cdSub, cdAdd, cdMul, cdConj, cdNeg, cdScale, cdZero]
    exact Prod.ext (Prod.ext (by ring0) (by ring0)) (Prod.ext (by ring0) (by ring0))

/-- `2×2` complex matrix determinant over `CD R 1`: `det [[a, b], [c, d]] = ad - bc`. -/
def mat2Det {R : Type} [CommRing R] (a b c d : CD R 1) : CD R 1 :=
  cdSub (cdMul a d) (cdMul b c)

/-- Hermitian `2×2` matrix `X(t, x, y, z) = [[t + z, x - iy], [x + iy, t - z]]` over `CD R 1`
    and its Lorentzian action `M X M†` by `M = [[a, b], [c, d]]`. -/
def herm2ActionDet {R : Type} [CommRing R] (a b c d : CD R 1) (t x y z : R) : R :=
  let x11 : CD R 1 := (t + z, 0)
  let x12 : CD R 1 := (x, -y)
  let x21 : CD R 1 := (x, y)
  let x22 : CD R 1 := (t - z, 0)
  let m11 := cdAdd (cdMul a x11) (cdMul b x21)
  let m12 := cdAdd (cdMul a x12) (cdMul b x22)
  let m21 := cdAdd (cdMul c x11) (cdMul d x21)
  let m22 := cdAdd (cdMul c x12) (cdMul d x22)
  let y11 := cdAdd (cdMul m11 (cdConj a)) (cdMul m12 (cdConj b))
  let y12 := cdAdd (cdMul m11 (cdConj c)) (cdMul m12 (cdConj d))
  let y21 := cdAdd (cdMul m21 (cdConj a)) (cdMul m22 (cdConj b))
  let y22 := cdAdd (cdMul m21 (cdConj c)) (cdMul m22 (cdConj d))
  cdRe (mat2Det y11 y12 y21 y22)

/-- **`3 + 1` Minkowski Spacetime & `SL(2, ℂ) → SO⁺(3, 1)` Lorentz Double Cover From `J₂(CD R 1)`:**
    1. The determinant of `X(t, x, y, z) ∈ J₂(ℂ)` equals the exact `3 + 1` Minkowski interval
       `t² - x² - y² - z²`.
    2. For ANY `M = [[a, b], [c, d]]` over `CD R 1`, `det(M X M†) = ‖det M‖² · (t² - x² - y² - z²)`.
    3. Hence whenever `det M = 1` (`M ∈ SL(2, ℂ)`), `M X M†` preserves `t² - x² - y² - z²` identically. -/
theorem minkowski_from_hermitian_cd1 {R : Type} [CommRing R]
    (a b c d : CD R 1) (t x y z : R) :
    cdRe (mat2Det ((t + z, 0) : CD R 1) (x, -y) (x, y) (t - z, 0)) =
      t * t - x * x - y * y - z * z ∧
    herm2ActionDet a b c d t x y z =
      cdNormSq (mat2Det a b c d) * (t * t - x * x - y * y - z * z) ∧
    (mat2Det a b c d = cdOne → herm2ActionDet a b c d t x y z = t * t - x * x - y * y - z * z) := by
  have hdet_mul : ∀ (p11 p12 p21 p22 q11 q12 q21 q22 : CD R 1),
      mat2Det (cdAdd (cdMul p11 q11) (cdMul p12 q21))
              (cdAdd (cdMul p11 q12) (cdMul p12 q22))
              (cdAdd (cdMul p21 q11) (cdMul p22 q21))
              (cdAdd (cdMul p21 q12) (cdMul p22 q22)) =
      cdMul (mat2Det p11 p12 p21 p22) (mat2Det q11 q12 q21 q22) := by
    intro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ ⟨d0, d1⟩ ⟨e0, e1⟩ ⟨f0, f1⟩ ⟨g0, g1⟩ ⟨h0, h1⟩
    dsimp only [mat2Det, cdAdd, cdSub, cdMul, cdConj]
    exact Prod.ext (by ring0) (by ring0)
  have hdet_dag : ∀ (p11 p12 p21 p22 : CD R 1),
      mat2Det (cdConj p11) (cdConj p21) (cdConj p12) (cdConj p22) =
      cdConj (mat2Det p11 p12 p21 p22) := by
    intro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ ⟨d0, d1⟩
    dsimp only [mat2Det, cdAdd, cdSub, cdMul, cdConj, cdNeg]
    exact Prod.ext (by ring0) (by ring0)
  have hXdet : mat2Det ((t + z, 0) : CD R 1) (x, -y) (x, y) (t - z, 0) =
      (t * t - x * x - y * y - z * z, 0) := by
    dsimp only [mat2Det, cdAdd, cdSub, cdMul, cdConj]
    exact Prod.ext (by ring0) (by ring0)
  have hact : herm2ActionDet a b c d t x y z =
      cdNormSq (mat2Det a b c d) * (t * t - x * x - y * y - z * z) := by
    dsimp only [herm2ActionDet]
    rw [hdet_mul, hdet_mul, hdet_dag, hXdet]
    rcases mat2Det a b c d with ⟨u, v⟩
    dsimp only [cdRe, cdNormSq, cdMul, cdConj, cdNeg, cdSub, cdAdd]; ring0
  refine ⟨?_, hact, ?_⟩
  · rw [hXdet]; rfl
  · intro hdet
    rw [hact, hdet, cdNormSq_one]; ring0

/-! ### Projection 4: Universal Finite Group Orthogonal Embedding (`G ↪ O(|G|)`) -/

/-- A self-contained finite group `(G, mul, one, inv)` enumerated by a duplicate-free
    complete list `elems : List G` (no Mathlib required; covers every finite group
    including symmetric groups, Lie-type groups, and all 26 sporadics / 6 Pariahs). -/
structure FinGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  decEq : DecidableEq G
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems

/-- Euclidean inner product on the `|G|`-dimensional vector space `G → R`. -/
def finDot {G R : Type} [CommRing R] (grp : FinGroup G) (v w : G → R) : R :=
  ringSum (grp.elems.map fun x => v x * w x)

/-- Left-regular Cayley representation of `G` on `G → R`: `(ρ(g) v)(x) = v(g⁻¹ x)`. -/
def cayleyRep {G R : Type} (grp : FinGroup G) (g : G) (v : G → R) : G → R :=
  fun x => v (grp.mul (grp.inv g) x)

/-- Helper: `ringSum` is invariant under list permutations (`List.Perm`). -/
theorem ringSum_perm {R : Type} [CommRing R] {xs ys : List R} (h : xs.Perm ys) :
    ringSum xs = ringSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => change x + ringSum _ = x + ringSum _; rw [ih]
  | swap x y l => change y + (x + ringSum l) = x + (y + ringSum l); ring0
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem perm_refl0 {α : Type} : (l : List α) → l.Perm l
  | [] => .nil
  | x :: xs => .cons x (perm_refl0 xs)

private theorem perm_symm0 {α : Type} {xs ys : List α} (h : xs.Perm ys) : ys.Perm xs := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih1 ih2 => exact ih2.trans ih1

private theorem mem_split_perm0 {α : Type} {a : α} {ys : List α} (h : a ∈ ys) :
    ∃ ys', ys.Perm (a :: ys') := by
  induction h with
  | head as => exact ⟨as, perm_refl0 _⟩
  | tail b _ ih =>
      obtain ⟨ys', hp⟩ := ih
      exact ⟨b :: ys', (List.Perm.cons b hp).trans (List.Perm.swap a b ys')⟩

private theorem perm_mem0 {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    ∀ x, x ∈ xs ↔ x ∈ ys := by
  induction h with
  | nil => intro _; exact ⟨id, id⟩
  | cons a _ ih =>
      intro x
      constructor
      · intro hx; cases hx with
        | head => exact .head _
        | tail _ h' => exact .tail _ ((ih x).mp h')
      · intro hx; cases hx with
        | head => exact .head _
        | tail _ h' => exact .tail _ ((ih x).mpr h')
  | swap a b l =>
      intro x
      constructor
      · intro hx; cases hx with
        | head => exact .tail _ (.head _)
        | tail _ hx' => cases hx' with
          | head => exact .head _
          | tail _ hx'' => exact .tail _ (.tail _ hx'')
      · intro hx; cases hx with
        | head => exact .tail _ (.head _)
        | tail _ hx' => cases hx' with
          | head => exact .head _
          | tail _ hx'' => exact .tail _ (.tail _ hx'')
  | trans _ _ ih1 ih2 =>
      intro x
      exact ⟨fun hx => (ih2 x).mp ((ih1 x).mp hx), fun hx => (ih1 x).mpr ((ih2 x).mpr hx)⟩

private theorem perm_nodup0 {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    xs.Nodup → ys.Nodup := by
  induction h with
  | nil => exact id
  | cons a hp ih =>
      intro hnd
      cases hnd with
      | cons h1 h2 => exact .cons (fun y hy => h1 y ((perm_mem0 hp y).mpr hy)) (ih h2)
  | swap a b l =>
      intro hnd
      cases hnd with
      | cons h1 h2 =>
          cases h2 with
          | cons h3 h4 =>
              refine .cons (fun y hy => ?_) (.cons (fun y hy => h1 y (.tail _ hy)) h4)
              cases hy with
              | head => exact fun he => h1 a (.head _) he.symm
              | tail _ hy' => exact h3 y hy'
  | trans _ _ ih1 ih2 => exact fun hnd => ih2 (ih1 hnd)

private theorem mem_map_intro0 {α β : Type} (f : α → β) {a : α} {l : List α} (h : a ∈ l) :
    f a ∈ l.map f := by
  induction h with
  | head _ => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem mem_map_elim0 {α β : Type} (f : α → β) {b : β} {l : List α} (h : b ∈ l.map f) :
    ∃ a, a ∈ l ∧ f a = b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      cases h with
      | head => exact ⟨x, .head _, rfl⟩
      | tail _ h' =>
          obtain ⟨a, ha, heq⟩ := ih h'
          exact ⟨a, .tail _ ha, heq⟩

private theorem pairwise_map0 {α β : Type} (f : α → β) {R : α → α → Prop} {S : β → β → Prop}
    (hf : ∀ x y, R x y → S (f x) (f y)) {l : List α} (h : List.Pairwise R l) :
    List.Pairwise S (l.map f) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
      refine .cons (fun b hb => ?_) ih
      obtain ⟨a, ha, rfl⟩ := mem_map_elim0 f hb
      exact hf _ a (h1 a ha)

private theorem perm_map0 {α β : Type} (f : α → β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.map f).Perm (ys.map f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (f x) ih
  | swap x y l => exact .swap (f x) (f y) (l.map f)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Helper: two duplicate-free lists with the same membership are permutations of each other. -/
theorem perm_of_nodup_same_mem {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y _ => exact False.elim (by cases (hmem y).mpr (.head _))
  | cons x xs' ih =>
      cases hx with
      | cons hx_notin hx' =>
          obtain ⟨ys', hpy⟩ := mem_split_perm0 ((hmem x).mp (.head _))
          have hy_cons : (x :: ys').Nodup := perm_nodup0 hpy hy
          cases hy_cons with
          | cons hy_notin hy' =>
              have hmem' : ∀ a, a ∈ xs' ↔ a ∈ ys' := by
                intro a
                constructor
                · intro ha
                  have ha_ys : a ∈ x :: ys' := (perm_mem0 hpy a).mp ((hmem a).mp (.tail _ ha))
                  cases ha_ys with
                  | head => exact False.elim (hx_notin x ha rfl)
                  | tail _ ha' => exact ha'
                · intro ha
                  have ha_xs : a ∈ x :: xs' := (hmem a).mpr ((perm_mem0 hpy a).mpr (.tail _ ha))
                  cases ha_xs with
                  | head => exact False.elim (hy_notin x ha rfl)
                  | tail _ ha' => exact ha'
              exact (List.Perm.cons x (ih hx' hy' hmem')).trans (perm_symm0 hpy)

/-- **Universal Finite Group Orthogonal Embedding Theorem (Cayley → `O(|G|)`):**
    For EVERY finite group `G` and EVERY commutative ring `R`, the left-regular
    Cayley representation `cayleyRep` is:
    1. Unital: `ρ(1) = id`
    2. Multiplicative: `ρ(g * h) = ρ(g) ∘ ρ(h)`
    3. Faithful (injective over `Int`): `ρ(g) = ρ(h) → g = h`
    4. Strictly orthogonal (`∈ O(|G|)`): `⟨ρ(g) v, ρ(g) w⟩ = ⟨v, w⟩` for all `v, w`! -/
theorem cayley_orthogonal_embedding {G : Type} (grp : FinGroup G) :
    (∀ (R : Type) [CommRing R] (v : G → R), cayleyRep grp grp.one v = v) ∧
    (∀ (R : Type) [CommRing R] (g h : G) (v : G → R),
      cayleyRep grp (grp.mul g h) v = cayleyRep grp g (cayleyRep grp h v)) ∧
    (∀ g h : G, (∀ v : G → Int, cayleyRep grp g v = cayleyRep grp h v) → g = h) ∧
    (∀ (R : Type) [CommRing R] (g : G) (v w : G → R),
      finDot grp (cayleyRep grp g v) (cayleyRep grp g w) = finDot grp v w) := by
  have hinv_one : grp.inv grp.one = grp.one := by
    have h := grp.mul_inv grp.one
    rw [grp.one_mul] at h; exact h
  have hinv_mul : ∀ g h, grp.inv (grp.mul g h) = grp.mul (grp.inv h) (grp.inv g) := by
    intro g h
    have h1 : grp.mul (grp.mul (grp.inv h) (grp.inv g)) (grp.mul g h) = grp.one := by
      rw [grp.mul_assoc, ← grp.mul_assoc (grp.inv g) g h, grp.inv_mul, grp.one_mul, grp.inv_mul]
    have h2 := congrArg (fun x => grp.mul x (grp.inv (grp.mul g h))) h1
    rw [grp.mul_assoc, grp.mul_inv, grp.mul_one, grp.one_mul] at h2
    exact h2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ v
    funext x
    dsimp only [cayleyRep]
    rw [hinv_one, grp.one_mul]
  · intro R _ g h v
    funext x
    dsimp only [cayleyRep]
    rw [hinv_mul, grp.mul_assoc]
  · intro g h heq
    letI := grp.decEq
    let delta : G → Int := fun x => if x = grp.one then 1 else 0
    have hval := congrFun (heq delta) g
    dsimp only [cayleyRep, delta] at hval
    rw [grp.inv_mul, ite_pos0 rfl] at hval
    match grp.decEq (grp.mul (grp.inv h) g) grp.one with
    | isTrue hhg =>
        have h1 := congrArg (grp.mul h) hhg
        rw [← grp.mul_assoc, grp.mul_inv, grp.one_mul, grp.mul_one] at h1
        exact h1
    | isFalse hne =>
        rw [ite_neg0 hne] at hval
        exact False.elim (Nat.noConfusion (Int.ofNat.inj hval))
  · intro R _ g v w
    dsimp only [finDot, cayleyRep]
    let shift : G → G := fun x => grp.mul (grp.inv g) x
    have hshift_inj : ∀ x y, shift x = shift y → x = y := by
      intro x y heq
      have h := congrArg (grp.mul g) heq
      dsimp only [shift] at h
      rw [← grp.mul_assoc, ← grp.mul_assoc, grp.mul_inv, grp.one_mul, grp.one_mul] at h
      exact h
    have hnodup : (grp.elems.map shift).Nodup :=
      pairwise_map0 shift (fun _ _ hne heq => hne (hshift_inj _ _ heq)) grp.nodup
    have hmem : ∀ a : G, a ∈ grp.elems.map shift ↔ a ∈ grp.elems := by
      intro a
      constructor
      · intro _; exact grp.complete a
      · intro _
        have hact : shift (grp.mul g a) = a := by
          dsimp only [shift]; rw [← grp.mul_assoc, grp.inv_mul, grp.one_mul]
        rw [← hact]
        exact mem_map_intro0 shift (grp.complete (grp.mul g a))
    have hperm : (grp.elems.map shift).Perm grp.elems :=
      perm_of_nodup_same_mem hnodup grp.nodup hmem
    have hmap_perm := perm_map0 (fun x => v x * w x) hperm
    rw [list_map_map0] at hmap_perm
    exact ringSum_perm hmap_perm

/-! ## 4. `G₂` Stabilizer Chain (`G₂ ⊃ SU(3) ⊃ SU(2) ≅ S³ ⊃ {1}`) -/

def G2Stab_u (φ : OctonionAut Int) : Prop := φ.toFun o1 = o1
def G2Stab_uv (φ : OctonionAut Int) : Prop := φ.toFun o1 = o1 ∧ φ.toFun o2 = o2
def G2Stab_uvp (φ : OctonionAut Int) : Prop :=
  φ.toFun o1 = o1 ∧ φ.toFun o2 = o2 ∧ φ.toFun o4 = o4

/-- Every `φ` in the `SU(2)` stabilizer `G2Stab_uv` fixes the quaternion frame `(1, o1, o2, o3)`
    pointwise and maps `o4` strictly into the orthogonal `4D` `S³` kernel. -/
theorem G2Stab_uv_action (φ : OctonionAut Int) (hφ : G2Stab_uv φ) :
    φ.toFun cdOne = cdOne ∧
    φ.toFun o1 = o1 ∧
    φ.toFun o2 = o2 ∧
    φ.toFun o3 = o3 ∧
    cdRe (φ.toFun o4) = 0 ∧
    cdNormSq (φ.toFun o4) = 1 ∧
    cdDot (φ.toFun o4) o1 = 0 ∧
    cdDot (φ.toFun o4) o2 = 0 ∧
    cdDot (φ.toFun o4) o3 = 0 := by
  have h1 := hφ.1
  have h2 := hφ.2
  have ho3 : (o3 : CD Int 3) = cdMul o1 o2 := rfl
  have h3 : φ.toFun o3 = o3 := by rw [ho3, φ.map_mul, h1, h2]
  have h4rn := octonionAut_preserves_re_and_normSq_int φ o4
  have h4re : cdRe (φ.toFun o4) = 0 := h4rn.1
  have h4nm : cdNormSq (φ.toFun o4) = 1 := h4rn.2
  have hd1 : cdDot (φ.toFun o4) o1 = 0 := by
    rw [← h1, octonionAut_preserves_dot_int φ o4 o1]; rfl
  have hd2 : cdDot (φ.toFun o4) o2 = 0 := by
    rw [← h2, octonionAut_preserves_dot_int φ o4 o2]; rfl
  have hd3 : cdDot (φ.toFun o4) o3 = 0 := by
    rw [← h3, octonionAut_preserves_dot_int φ o4 o3]; rfl
  exact ⟨φ.map_one, h1, h2, h3, h4re, h4nm, hd1, hd2, hd3⟩

/-- Fixing the full perpendicular triple `(o1, o2, o4)` collapses `G₂` uniquely to the identity. -/
theorem G2Stab_uvp_is_identity (φ : OctonionAut Int) (hφ : G2Stab_uvp φ) :
    ∀ x : CD Int 3, φ.toFun x = x := by
  let idAut : OctonionAut Int :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_one := rfl, map_add := fun _ _ => rfl, map_scale := fun _ _ => rfl, map_mul := fun _ _ => rfl }
  exact octonionAut_ext_on_triple φ idAut hφ.1 hφ.2.1 hφ.2.2

/-! ### Projection 5: Isometric Embedding of Every Finite-Dimensional Space (`R^m ↪ CD R m`) -/

private theorem nat_zero_add0 (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem nat_two_pow_succ0 (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  change (0 + 2 ^ k) + 2 ^ k = 2 ^ k + 2 ^ k
  rw [nat_zero_add0]

private theorem nat_le_add_right0 (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ _ ih => exact Nat.le_succ_of_le ih

private theorem nat_add_lt_add_right0 {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  induction c with
  | zero => exact h
  | succ _ ih => exact Nat.succ_lt_succ ih

private theorem nat_add_le_add0 {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have step1 : ∀ n : Nat, a + n ≤ b + n := by
    intro n
    induction n with
    | zero => exact h1
    | succ _ ih => exact Nat.succ_le_succ ih
  have step2 : b + c ≤ b + d := by
    induction h2 with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_succ_of_le ih
  exact Nat.le_trans (step1 c) step2

private theorem nat_one_le_two_pow0 (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ _ ih =>
      rw [nat_two_pow_succ0]
      exact Nat.le_trans ih (nat_le_add_right0 _ _)

private theorem nat_lt_two_pow_succ0 {k i : Nat} (h : i < 2 ^ k) : i < 2 ^ (k + 1) := by
  rw [nat_two_pow_succ0]
  exact Nat.lt_of_lt_of_le h (nat_le_add_right0 _ _)

private theorem nat_add_lt_two_pow_succ0 {k i : Nat} (h : i < 2 ^ k) : i + 2 ^ k < 2 ^ (k + 1) := by
  rw [nat_two_pow_succ0]
  exact nat_add_lt_add_right0 h (2 ^ k)

private theorem nat_sub_lt_two_pow0 {k i : Nat} (h1 : i < 2 ^ (k + 1)) (h2 : ¬ (i < 2 ^ k)) :
    i - 2 ^ k < 2 ^ k := by
  have hge : 2 ^ k ≤ i := nat_le_of_not_lt _ _ h2
  have hadd : (i - 2 ^ k) + 2 ^ k < 2 ^ k + 2 ^ k := by
    rw [nat_sub_add_cancel hge, ← nat_two_pow_succ0]
    exact h1
  -- cancel `+ 2 ^ k` on the right from `<`:
  have hcancel : ∀ {a b c : Nat}, a + c < b + c → a < b := by
    intro a b c
    induction c with
    | zero => exact id
    | succ m ih => intro hlt; exact ih (Nat.lt_of_succ_lt_succ hlt)
  exact hcancel hadd

def pow2Dot {R : Type} [CommRing R] : (k : Nat) → (Fin (2 ^ k) → R) → (Fin (2 ^ k) → R) → R
  | 0, v, w => v ⟨0, Nat.zero_lt_succ 0⟩ * w ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, v, w =>
      let vL : Fin (2 ^ k) → R := fun i => v ⟨i.val, nat_lt_two_pow_succ0 i.isLt⟩
      let vR : Fin (2 ^ k) → R := fun i => v ⟨i.val + 2 ^ k, nat_add_lt_two_pow_succ0 i.isLt⟩
      let wL : Fin (2 ^ k) → R := fun i => w ⟨i.val, nat_lt_two_pow_succ0 i.isLt⟩
      let wR : Fin (2 ^ k) → R := fun i => w ⟨i.val + 2 ^ k, nat_add_lt_two_pow_succ0 i.isLt⟩
      pow2Dot k vL wL + pow2Dot k vR wR

def vecToCD {R : Type} : (k : Nat) → (Fin (2 ^ k) → R) → CD R k
  | 0, v => v ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, v =>
      (vecToCD k (fun i => v ⟨i.val, nat_lt_two_pow_succ0 i.isLt⟩),
       vecToCD k (fun i => v ⟨i.val + 2 ^ k, nat_add_lt_two_pow_succ0 i.isLt⟩))

def cdToVec {R : Type} : (k : Nat) → CD R k → (Fin (2 ^ k) → R)
  | 0, x => fun _ => x
  | k + 1, (a, b) => fun i =>
      if h : i.val < 2 ^ k then
        cdToVec k a ⟨i.val, h⟩
      else
        cdToVec k b ⟨i.val - 2 ^ k, nat_sub_lt_two_pow0 i.isLt h⟩

private theorem vecToCD_congr0 {R : Type} :
    (k : Nat) → (u v : Fin (2 ^ k) → R) → (∀ i, u i = v i) → vecToCD k u = vecToCD k v
  | 0, _, _, h => h ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, _, _, h =>
      Prod.ext
        (vecToCD_congr0 k _ _ fun i => h ⟨i.val, nat_lt_two_pow_succ0 i.isLt⟩)
        (vecToCD_congr0 k _ _ fun i => h ⟨i.val + 2 ^ k, nat_add_lt_two_pow_succ0 i.isLt⟩)

theorem vecToCD_cdToVec {R : Type} : (k : Nat) → (x : CD R k) → vecToCD k (cdToVec k x) = x
  | 0, _ => rfl
  | k + 1, (a, b) => by
      apply Prod.ext
      · change vecToCD k (fun i : Fin (2 ^ k) =>
            if h : i.val < 2 ^ k then cdToVec k a ⟨i.val, h⟩
            else cdToVec k b ⟨i.val - 2 ^ k, _⟩) = a
        rw [vecToCD_congr0 k _ (cdToVec k a) (fun i => dite_pos0 i.isLt)]
        exact vecToCD_cdToVec k a
      · change vecToCD k (fun i : Fin (2 ^ k) =>
            if h : i.val + 2 ^ k < 2 ^ k then cdToVec k a ⟨i.val + 2 ^ k, h⟩
            else cdToVec k b ⟨i.val + 2 ^ k - 2 ^ k, _⟩) = b
        have hR : ∀ i : Fin (2 ^ k),
            (if h : i.val + 2 ^ k < 2 ^ k then cdToVec k a ⟨i.val + 2 ^ k, h⟩
             else cdToVec k b ⟨i.val + 2 ^ k - 2 ^ k,
               nat_sub_lt_two_pow0 (nat_add_lt_two_pow_succ0 i.isLt) h⟩) =
            cdToVec k b i := by
          intro ⟨j, hj⟩
          have hnot : ¬ (j + 2 ^ k < 2 ^ k) :=
            nat_not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
              (Nat.succ_le_succ (nat_le_add_right0 (2 ^ k) j |> fun h => by rw [Nat.add_comm]; exact h)))
          rw [dite_neg0 hnot]
          exact congrArg (cdToVec k b) (Fin.ext (nat_add_sub_cancel j (2 ^ k)))
        rw [vecToCD_congr0 k _ (cdToVec k b) hR]
        exact vecToCD_cdToVec k b

private theorem cdToVec_vecToCD_apply0 {R : Type} :
    (k : Nat) → (v : Fin (2 ^ k) → R) → (i : Fin (2 ^ k)) → cdToVec k (vecToCD k v) i = v i
  | 0, v, ⟨j, hj⟩ => by
      cases j with
      | zero => rfl
      | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hj))
  | k + 1, v, ⟨j, hj⟩ => by
      change (if h : j < 2 ^ k then
                cdToVec k (vecToCD k (fun i => v ⟨i.val, nat_lt_two_pow_succ0 i.isLt⟩)) ⟨j, h⟩
              else
                cdToVec k (vecToCD k (fun i => v ⟨i.val + 2 ^ k, nat_add_lt_two_pow_succ0 i.isLt⟩))
                  ⟨j - 2 ^ k, nat_sub_lt_two_pow0 hj h⟩) = v ⟨j, hj⟩
      match nat_lt_or_ge j (2 ^ k) with
      | Or.inl hlt =>
          rw [dite_pos0 hlt, cdToVec_vecToCD_apply0 k]
      | Or.inr hge =>
          have hnot : ¬ (j < 2 ^ k) := nat_not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_succ hge))
          rw [dite_neg0 hnot, cdToVec_vecToCD_apply0 k]
          exact congrArg v (Fin.ext (nat_sub_add_cancel hge))

theorem cdToVec_vecToCD {R : Type} :
    (k : Nat) → (v : Fin (2 ^ k) → R) → cdToVec k (vecToCD k v) = v :=
  fun k v => funext (cdToVec_vecToCD_apply0 k v)

theorem vecToCD_add {R : Type} [CommRing R] :
    (k : Nat) → (v w : Fin (2 ^ k) → R) →
      vecToCD k (fun i => v i + w i) = cdAdd (vecToCD k v) (vecToCD k w)
  | 0, _, _ => rfl
  | k + 1, _, _ => Prod.ext (vecToCD_add k _ _) (vecToCD_add k _ _)

theorem vecToCD_scale {R : Type} [CommRing R] :
    (k : Nat) → (s : R) → (v : Fin (2 ^ k) → R) →
      vecToCD k (fun i => s * v i) = cdScale s (vecToCD k v)
  | 0, _, _ => rfl
  | k + 1, s, _ => Prod.ext (vecToCD_scale k s _) (vecToCD_scale k s _)

theorem vecToCD_dot {R : Type} [CommRing R] :
    (k : Nat) → (v w : Fin (2 ^ k) → R) →
      cdDot (vecToCD k v) (vecToCD k w) = pow2Dot k v w
  | 0, _, _ => rfl
  | k + 1, v, w => by
      change cdDot (vecToCD k _) (vecToCD k _) + cdDot (vecToCD k _) (vecToCD k _) =
             pow2Dot k _ _ + pow2Dot k _ _
      rw [vecToCD_dot k, vecToCD_dot k]

theorem le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.zero_le 1
  | succ k ih =>
      rw [nat_two_pow_succ0]
      exact nat_add_le_add0 ih (nat_one_le_two_pow0 k)

def embedRm {R : Type} [CommRing R] (m : Nat) (v : Fin m → R) : CD R m :=
  vecToCD m (fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0)

/-- **Universal Finite-Dimensional Euclidean Embedding Theorem (`R^m ↪ CD R m`):**
    Every `m`-dimensional vector space `R^m` embeds linearly, injectively, and
    isometrically into the Cayley–Dickson tower `CD R m`. -/
theorem embedRm_linear_injective_isometric {R : Type} [CommRing R] (m : Nat) :
    (∀ v w : Fin m → R, embedRm m (fun i => v i + w i) = cdAdd (embedRm m v) (embedRm m w)) ∧
    (∀ (s : R) (v : Fin m → R), embedRm m (fun i => s * v i) = cdScale s (embedRm m v)) ∧
    (∀ v w : Fin m → R, embedRm m v = embedRm m w → v = w) ∧
    (∀ v w : Fin m → R,
      cdDot (embedRm m v) (embedRm m w) =
        pow2Dot m (fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0)
                  (fun i => if h : i.val < m then w ⟨i.val, h⟩ else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w
    dsimp only [embedRm]
    rw [← vecToCD_add]
    apply vecToCD_congr0 m
    intro i
    match nat_lt_or_ge i.val m with
    | Or.inl hlt => rw [dite_pos0 hlt, dite_pos0 hlt, dite_pos0 hlt]
    | Or.inr hge =>
        have hnot : ¬ (i.val < m) := nat_not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_succ hge))
        rw [dite_neg0 hnot, dite_neg0 hnot, dite_neg0 hnot]; ring0
  · intro s v
    dsimp only [embedRm]
    rw [← vecToCD_scale]
    apply vecToCD_congr0 m
    intro i
    match nat_lt_or_ge i.val m with
    | Or.inl hlt => rw [dite_pos0 hlt, dite_pos0 hlt]
    | Or.inr hge =>
        have hnot : ¬ (i.val < m) := nat_not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_succ hge))
        rw [dite_neg0 hnot, dite_neg0 hnot]; ring0
  · intro v w heq
    funext ⟨j, hj⟩
    have hj2 : j < 2 ^ m := Nat.lt_of_lt_of_le hj (le_two_pow m)
    have hv := congrArg (fun c => cdToVec m c ⟨j, hj2⟩) heq
    dsimp only [embedRm] at hv
    rw [cdToVec_vecToCD_apply0, cdToVec_vecToCD_apply0, dite_pos0 hj, dite_pos0 hj] at hv
    exact hv
  · intro v w
    exact vecToCD_dot m _ _

/-! ## 9. The `S¹ ↔ S¹⁵` Duality & Four-`S³`-Quadrant Theorem (ALL Commutative Rings `R`)

This section proves constructively (over ANY commutative ring `R`, zero continuum axioms,
zero `Classical.choice`, zero `propext`, zero `Quot.sound`) that `S¹` (`CD R 1`) and `S¹⁵`
(`CD R 4`) are algebraically dual ends of the exact same `k = 4` quarter-turn generator:

1. Embedding `ι_{u,v} : CD R 1 → CD R 4`, `(a, b) ↦ (a • u, b • v)` sends the two axes
   `(1, 0), (0, 1)` to two exact `16D` quarter-turns `L_U² = -r₁ I`, `L_V² = -r₂ I`.
2. The composite operator `M = L_U ∘ L_V` satisfies the exact `k = 4` cyclic law
   `M⁴ = (r₁ r₂)² • I₁₆`, splitting `CD R 4` into **four `4D` (`S³`) quadrants** matching
   `{+1, -1, +i, -i}`:
   - Quadrant `+1` (`ker L_A`): `M X = +r • X`, `H X = +2r • X`, `K X = 0`.
   - Quadrant `-1` (`ker L_{A'}`): `M X = -r • X`, `H X = -2r • X`, `K X = 0`.
   - Quadrants `+i, -i` (`(H_{u,v}, 0)` and `(0, H_{u,v})`): `H X = 0`, `M` swaps the two
     `4D` (`S³`) halves with `M² X = -r₁ r₂ • X` (exact quarter-turn `J`).
3. The Master `S¹ ↔ S¹⁵` Operator Identity expresses the pairwise `S¹⁵` observer product
   `2 • (conj(ι z) * (ι w * X))` directly from the three `S¹` invariants `⟨z, w⟩ = Re(z̄ w)`,
   the symplectic form `ω(z, w) = Im(z̄ w)`, and the Hopf phase `Im(z w)`, yielding exact
   `S¹` quarter-turn conservation `‖ι(z) X‖² + ‖ι(Jz) X‖² = 2 r ‖z‖² ‖X‖²` at every angle.
-/

private theorem cdDot_add_left1 {R : Type} [CommRing R] : {n : Nat} → (a b c : CD R n) →
    cdDot (cdAdd a b) c = cdDot a c + cdDot b c
  | 0, a, b, c => by dsimp only [cdDot, cdAdd]; ring0
  | _ + 1, (a1, a2), (b1, b2), (c1, c2) => by
      change cdDot (cdAdd a1 b1) c1 + cdDot (cdAdd a2 b2) c2 =
             (cdDot a1 c1 + cdDot a2 c2) + (cdDot b1 c1 + cdDot b2 c2)
      rw [cdDot_add_left1 a1 b1 c1, cdDot_add_left1 a2 b2 c2]; ring0

private theorem cdDot_add_right1 {R : Type} [CommRing R] {n : Nat} (a b c : CD R n) :
    cdDot a (cdAdd b c) = cdDot a b + cdDot a c := by
  rw [cdDot_comm, cdDot_add_left1, cdDot_comm b a, cdDot_comm c a]

private theorem cdDot_scale_left1 {R : Type} [CommRing R] (s : R) : {n : Nat} → (a b : CD R n) →
    cdDot (cdScale s a) b = s * cdDot a b
  | 0, a, b => by dsimp only [cdDot, cdScale]; ring0
  | _ + 1, (a1, a2), (b1, b2) => by
      change cdDot (cdScale s a1) b1 + cdDot (cdScale s a2) b2 = s * (cdDot a1 b1 + cdDot a2 b2)
      rw [cdDot_scale_left1 s a1 b1, cdDot_scale_left1 s a2 b2]; ring0

private theorem cdDot_scale_right1 {R : Type} [CommRing R] (s : R) {n : Nat} (a b : CD R n) :
    cdDot a (cdScale s b) = s * cdDot a b := by
  rw [cdDot_comm, cdDot_scale_left1, cdDot_comm]

private theorem cdDot_neg_left1 {R : Type} [CommRing R] {n : Nat} (a b : CD R n) :
    cdDot (cdNeg a) b = - cdDot a b := by
  rw [cdDot_comm, cdDot_neg_right, cdDot_comm]

private theorem cdDot_sub_left1 {R : Type} [CommRing R] {n : Nat} (a b c : CD R n) :
    cdDot (cdSub a b) c = cdDot a c - cdDot b c := by
  rw [cdSub_eq_add_neg, cdDot_add_left1, cdDot_neg_left1]; ring0

private theorem cdScale_sub_right1 {R : Type} [CommRing R] (s : R) {n : Nat} (a b : CD R n) :
    cdScale s (cdSub a b) = cdSub (cdScale s a) (cdScale s b) := by
  rw [cdSub_eq_add_neg, cdScale_add_right, cdScale_neg, ← cdSub_eq_add_neg]

private theorem cdScale_sub_left1 {R : Type} [CommRing R] (r s : R) {n : Nat} (x : CD R n) :
    cdScale (r - s) x = cdSub (cdScale r x) (cdScale s x) := by
  have h : r - s = r + (-s) := by ring0
  rw [h, cdScale_add_left, cdScale_neg_scalar, ← cdSub_eq_add_neg]

private theorem cdAdd_cancel_right1 {R : Type} [CommRing R] {n : Nat} {a b k : CD R n}
    (h : cdAdd a k = cdAdd b k) : a = b := by
  rw [cdAdd_comm a k, cdAdd_comm b k] at h
  exact cdAdd_cancel_left0 h

/-- Embedding of the `S¹` plane `CD R 1` into `S¹⁵` (`CD R 4`) along two octonions `(u, v)`:
    `ι_{u,v}(a, b) = (a • u, b • v)`. -/
def s15Embed {R : Type} [CommRing R] (u v : CD R 3) (z : CD R 1) : CD R 4 :=
  (cdScale z.1 u, cdScale z.2 v)

/-- The canonical `S¹` quarter-turn `J(a, b) = (-b, a)` on `CD R 1`. -/
def s1QuarterTurn {R : Type} [CommRing R] (z : CD R 1) : CD R 1 :=
  (-z.2, z.1)

/-- Left multiplication by the left octonion half `U = (u, 0)` in `CD R 4`. -/
def s15OpU {R : Type} [CommRing R] (u : CD R 3) (X : CD R 4) : CD R 4 :=
  cdMul (u, cdZero) X

/-- Left multiplication by the right octonion half `V = (0, v)` in `CD R 4`. -/
def s15OpV {R : Type} [CommRing R] (v : CD R 3) (X : CD R 4) : CD R 4 :=
  cdMul (cdZero, v) X

/-- Composite `16D` interaction cycle operator `M = L_U ∘ L_V`. -/
def s15CycleOp {R : Type} [CommRing R] (u v : CD R 3) (X : CD R 4) : CD R 4 :=
  s15OpU u (s15OpV v X)

/-- Symmetric anticommutator `H = L_U L_V + L_V L_U` (octonion associator on each half). -/
def s15AssocOp {R : Type} [CommRing R] (u v : CD R 3) (X : CD R 4) : CD R 4 :=
  cdAdd (s15OpU u (s15OpV v X)) (s15OpV v (s15OpU u X))

/-- Skew-symmetric commutator `K = L_U L_V - L_V L_U` (symplectic quarter-turn on `V_0`). -/
def s15SympOp {R : Type} [CommRing R] (u v : CD R 3) (X : CD R 4) : CD R 4 :=
  cdSub (s15OpU u (s15OpV v X)) (s15OpV v (s15OpU u X))

/-- Octonion reflection across `H_{u,v} = span{1, u, v, uv}`: `T_{u,v}(x) = -u((u(xv))v)`. -/
def octRefl {R : Type} [CommRing R] (u v x : CD R 3) : CD R 3 :=
  cdNeg (cdMul u (cdMul (cdMul u (cdMul x v)) v))

/-- **Both halves `U = (u, 0)` and `V = (0, v)` are exact `16D` quarter-turns (`J² = -r I₁₆`):**
    for any purely imaginary `u, v : CD R 3` and any `X : CD R 4`,
    `L_U² X = -‖u‖² • X` and `L_V² X = -‖v‖² • X`. -/
theorem s15_halves_quarter_turn {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (X : CD R 4) :
    s15OpU u (s15OpU u X) = cdNeg (cdScale (cdNormSq u) X) ∧
    s15OpV v (s15OpV v X) = cdNeg (cdScale (cdNormSq v) X) := by
  let _ := hv  -- `V = (0, v)` is purely imaginary for every `v : CD R 3`.
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  let U : CD R 4 := (u, cdZero)
  let V : CD R 4 := (cdZero, v)
  have hU : cdConj U = cdNeg U := by
    change (cdConj u, cdNeg (cdZero : CD R 3)) = (cdNeg u, cdNeg (cdZero : CD R 3))
    rw [hcu]
  have hV : cdConj V = cdNeg V := by
    change (cdConj (cdZero : CD R 3), cdNeg v) = (cdNeg (cdZero : CD R 3), cdNeg v)
    rw [cdConj_zero, cdNeg_zero]
  have hcancelU := (embedBlock_alternativity_cancel 1 (.flip false .base) u X).1
  have hcancelV := (embedBlock_alternativity_cancel 1 (.flip true .base) v X).1
  change cdMul (cdConj U) (cdMul U X) = cdScale (cdNormSq u) X at hcancelU
  change cdMul (cdConj V) (cdMul V X) = cdScale (cdNormSq v) X at hcancelV
  rw [hU, cdMul_neg_left] at hcancelU
  rw [hV, cdMul_neg_left] at hcancelV
  constructor
  · have h1 := congrArg cdNeg hcancelU
    rw [cdNeg_neg] at h1
    exact h1
  · have h2 := congrArg cdNeg hcancelV
    rw [cdNeg_neg] at h2
    exact h2

/-- General imaginary octonion anticommutator: for purely imaginary `a` (`Re a = 0`) and ANY `y`,
    `a*y + y*a = (2 Re y) a - (2 ⟨a, y⟩) 1`. -/
private theorem cd3_imag_anticomm_general0 {R : Type} [CommRing R] (a y : CD R 3)
    (ha : cdRe a = 0) :
    cdAdd (cdMul a y) (cdMul y a) =
      cdSub (cdScale (2 * cdRe y) a) (cdScale (2 * cdDot a y) cdOne) := by
  have hReAY : cdRe (cdAdd a y) = cdRe y := by rw [cdRe_add0, ha]; ring0
  have hsq := cd3_quadratic (cdAdd a y)
  rw [cdMul_add_left, cdMul_add_right, cdMul_add_right,
      cd3_imag_sq a ha, cd3_quadratic y, hReAY, cdNormSq_add_polar0] at hsq
  have hlhs :
      cdAdd (cdAdd (cdNeg (cdScale (cdNormSq a) cdOne)) (cdMul a y))
            (cdAdd (cdMul y a) (cdSub (cdScale (2 * cdRe y) y) (cdScale (cdNormSq y) cdOne))) =
      cdAdd (cdAdd (cdNeg (cdScale (cdNormSq a) cdOne))
                   (cdSub (cdScale (2 * cdRe y) y) (cdScale (cdNormSq y) cdOne)))
            (cdAdd (cdMul a y) (cdMul y a)) := by
    rw [cdAdd_comm (cdMul y a)]
    exact cdAdd_four_swap _ _ _ _
  have hrhs :
      cdSub (cdScale (2 * cdRe y) (cdAdd a y))
            (cdScale (cdNormSq a + cdNormSq y + 2 * cdDot a y) cdOne) =
      cdAdd (cdAdd (cdNeg (cdScale (cdNormSq a) cdOne))
                   (cdSub (cdScale (2 * cdRe y) y) (cdScale (cdNormSq y) cdOne)))
            (cdSub (cdScale (2 * cdRe y) a) (cdScale (2 * cdDot a y) cdOne)) := by
    rw [cdScale_add_right, cdScale_add_left, cdScale_add_left,
        cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg,
        cdNeg_add, cdNeg_add]
    let t1 : CD R 3 := cdScale (2 * cdRe y) a
    let t2 : CD R 3 := cdScale (2 * cdRe y) y
    let n1 : CD R 3 := cdNeg (cdScale (cdNormSq a) (cdOne : CD R 3))
    let n2 : CD R 3 := cdNeg (cdScale (cdNormSq y) (cdOne : CD R 3))
    let n3 : CD R 3 := cdNeg (cdScale (2 * cdDot a y) (cdOne : CD R 3))
    change cdAdd (cdAdd t1 t2) (cdAdd (cdAdd n1 n2) n3) =
           cdAdd (cdAdd n1 (cdAdd t2 n2)) (cdAdd t1 n3)
    calc
      cdAdd (cdAdd t1 t2) (cdAdd (cdAdd n1 n2) n3)
        = cdAdd (cdAdd t2 t1) (cdAdd (cdAdd n1 n2) n3) := by rw [cdAdd_comm t1 t2]
      _ = cdAdd (cdAdd t2 (cdAdd n1 n2)) (cdAdd t1 n3) := cdAdd_four_swap t2 t1 (cdAdd n1 n2) n3
      _ = cdAdd (cdAdd n1 (cdAdd t2 n2)) (cdAdd t1 n3) := by
            congr 1
            rw [← cdAdd_assoc, cdAdd_comm t2 n1, cdAdd_assoc]
  rw [hlhs, hrhs] at hsq
  exact cdAdd_cancel_left0 hsq

/-- Sandwich identity for any purely imaginary octonion `a` (`Re a = 0`) and ANY `y : CD R 3`:
    `a * (y * a) = ‖a‖² • y - (2 ‖a‖² Re y) • 1 - (2 ⟨a, y⟩) • a`. -/
private theorem cd3_imag_sandwich0 {R : Type} [CommRing R] (a y : CD R 3)
    (ha : cdRe a = 0) :
    cdMul a (cdMul y a) =
      cdSub (cdScale (cdNormSq a) y)
        (cdAdd (cdScale (2 * cdNormSq a * cdRe y) cdOne) (cdScale (2 * cdDot a y) a)) := by
  rw [← cd3_flexible]
  have hanti := cd3_imag_anticomm_general0 a y ha
  have hay : cdMul a y = cdSub (cdSub (cdScale (2 * cdRe y) a) (cdScale (2 * cdDot a y) cdOne))
                               (cdMul y a) := by
    have h1 := congrArg (fun w => cdSub w (cdMul y a)) hanti
    rw [cdSub_eq_add_neg, cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right] at h1
    exact h1
  rw [hay, cdMul_sub_left, cdMul_sub_left, cdMul_scale_left, cdMul_scale_left,
      cd3_imag_sq a ha, cdMul_one_left, cd3_right_alt, cd3_imag_sq a ha,
      cdMul_neg_right, cdMul_scale_right, cdMul_one_right,
      cdScale_neg, ← cdScale_mul]
  have hs : 2 * cdRe y * cdNormSq a = 2 * cdNormSq a * cdRe y := by ring0
  rw [hs, cdSub_eq_add_neg, cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_neg, cdNeg_add,
      cdAdd_comm _ (cdScale (cdNormSq a) y)]

/-- **Exact Octonion Reflection Formula (`T_{u,v}(x) = -u((u(xv))v)` over ANY ring `R`):**
    For any purely imaginary orthogonal octonions `u, v` (`r₁ = ‖u‖²`, `r₂ = ‖v‖²`) and ANY `x`,
    `T_{u,v}(x) = r₁ r₂ • x - 2 • (r₁ r₂ ⟨x, 1⟩ • 1 + r₂ ⟨x, u⟩ • u + r₁ ⟨x, v⟩ • v + ⟨x, uv⟩ • uv)`.
    Equivalently, `T_{u,v}` acts as `-r₁ r₂ I` on `H_{u,v} = span{1, u, v, uv}` and `+r₁ r₂ I` on `H_{u,v}⊥`. -/
theorem cd3_imag_reflection_formula {R : Type} [CommRing R] (u v x : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) :
    octRefl u v x =
      cdSub (cdScale (cdNormSq u * cdNormSq v) x)
        (cdAdd (cdAdd (cdScale (2 * cdNormSq u * cdNormSq v * cdDot x cdOne) cdOne)
                      (cdScale (2 * cdNormSq v * cdDot x u) u))
               (cdAdd (cdScale (2 * cdNormSq u * cdDot x v) v)
                      (cdScale (2 * cdDot x (cdMul u v)) (cdMul u v)))) := by
  dsimp only [octRefl]
  have hskew := cd3_assoc_skew_right u (cdMul x v) v
  have hstep1 :
      cdMul (cdMul u (cdMul x v)) v =
        cdAdd (cdAdd (cdMul u (cdMul (cdMul x v) v)) (cdMul u (cdMul v (cdMul x v))))
              (cdNeg (cdMul (cdMul u v) (cdMul x v))) := by
    have h1 := congrArg (fun w => cdAdd w (cdMul u (cdMul (cdMul x v) v))) hskew
    rw [cdSub_eq_add_neg, cdAdd_assoc, cdAdd_comm (cdNeg _) (cdMul u (cdMul (cdMul x v) v)),
        cdAdd_neg_cancel, cdAdd_zero_right, cdNeg_sub, cdSub_eq_add_neg] at h1
    rw [h1, cdAdd_comm (cdMul u (cdMul v (cdMul x v))), cdAdd_assoc,
        cdAdd_comm (cdNeg (cdMul (cdMul u v) (cdMul x v))),
        cdAdd_comm (cdMul u (cdMul (cdMul x v) v))]
  have hterm1 : cdMul u (cdMul (cdMul x v) v) = cdNeg (cdScale (cdNormSq v) (cdMul u x)) := by
    rw [cd3_right_alt, cd3_imag_sq v hv, cdMul_neg_right, cdMul_scale_right, cdMul_one_right,
        cdMul_neg_right, cdMul_scale_right]
  have hterm2 :
      cdMul u (cdMul v (cdMul x v)) =
        cdSub (cdScale (cdNormSq v) (cdMul u x))
          (cdAdd (cdScale (2 * cdNormSq v * cdRe x) u)
                 (cdScale (2 * cdDot v x) (cdMul u v))) := by
    rw [cd3_imag_sandwich0 v x hv, cdMul_sub_right, cdMul_add_right,
        cdMul_scale_right, cdMul_scale_right, cdMul_scale_right, cdMul_one_right]
  have hL := (cd_two_reference_consistent_all (R := R) (n := 3)).1
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  have hReUX : cdRe (cdMul u x) = - cdDot x u := by
    rw [← cdDot_one_left0, cdDot_comm, hL u x cdOne, cdMul_one_right, hcu, cdDot_neg_right]
  have hDotVUX : cdDot v (cdMul u x) = - cdDot x (cdMul u v) := by
    rw [cdDot_comm, hL u x v, hcu, cdMul_neg_left, cdDot_neg_right]
  have hterm3 :
      cdNeg (cdMul (cdMul u v) (cdMul x v)) =
        cdAdd (cdScale (cdNormSq v) (cdMul u x))
          (cdAdd (cdScale (2 * cdNormSq v * cdDot x u) cdOne)
                 (cdScale (2 * cdDot x (cdMul u v)) v)) := by
    have hflip : cdMul (cdMul u v) (cdMul x v) = cdNeg (cdMul (cdMul v u) (cdMul x v)) := by
      rw [cd3_imag_anticomm u v hu hv huv, cdMul_neg_left]
    rw [hflip, cdNeg_neg,
        cd3_moufang_middle v u x, cd3_imag_sandwich0 v (cdMul u x) hv,
        hReUX, hDotVUX]
    have hs1 : 2 * cdNormSq v * (-cdDot x u) = -(2 * cdNormSq v * cdDot x u) := by ring0
    have hs2 : 2 * (-cdDot x (cdMul u v)) = -(2 * cdDot x (cdMul u v)) := by ring0
    rw [hs1, hs2, cdScale_neg_scalar, cdScale_neg_scalar, cdSub_eq_add_neg,
        cdNeg_add, cdNeg_neg, cdNeg_neg]
  have h12 :
      cdAdd (cdMul u (cdMul (cdMul x v) v)) (cdMul u (cdMul v (cdMul x v))) =
        cdNeg (cdAdd (cdScale (2 * cdNormSq v * cdRe x) u)
                     (cdScale (2 * cdDot v x) (cdMul u v))) := by
    rw [hterm1, hterm2, cdSub_eq_add_neg, ← cdAdd_assoc,
        cdAdd_comm (cdNeg _) (cdScale (cdNormSq v) (cdMul u x)),
        cdAdd_neg_cancel, cdAdd_zero_left]
  rw [hstep1, h12, hterm3, cdMul_add_right, cdMul_neg_right, cdNeg_add, cdNeg_neg]
  rw [cdMul_add_right, cdMul_scale_right, cdMul_scale_right,
      cd3_imag_sq u hu, cd3_left_alt u v, cd3_imag_sq u hu,
      cdMul_neg_left, cdMul_scale_left, cdMul_one_left,
      cdScale_neg, cdScale_neg, ← cdScale_mul, ← cdScale_mul]
  rw [cdMul_add_right, cdMul_add_right,
      cdMul_scale_right, cdMul_scale_right, cdMul_scale_right,
      cd3_left_alt u x, cd3_imag_sq u hu, cdMul_neg_left, cdMul_scale_left, cdMul_one_left,
      cdMul_one_right, cdScale_neg, ← cdScale_mul,
      cdNeg_add, cdNeg_neg, cdNeg_add]
  have hr1 : 2 * cdNormSq v * cdRe x * cdNormSq u = 2 * cdNormSq u * cdNormSq v * cdDot x cdOne := by
    rw [cdDot_comm x cdOne, cdDot_one_left0]; ring0
  have hr2 : 2 * cdDot v x * cdNormSq u = 2 * cdNormSq u * cdDot x v := by
    rw [cdDot_comm v x]; ring0
  have hr3 : cdNormSq v * cdNormSq u = cdNormSq u * cdNormSq v := by ring0
  rw [hr1, hr2, hr3]
  rw [cdSub_eq_add_neg, cdNeg_add, cdNeg_add, cdNeg_add]
  let a0 : CD R 3 := cdScale (cdNormSq u * cdNormSq v) x
  let d1 : CD R 3 := cdNeg (cdScale (2 * cdNormSq u * cdNormSq v * cdDot x (cdOne : CD R 3)) (cdOne : CD R 3))
  let d2 : CD R 3 := cdNeg (cdScale (2 * cdNormSq v * cdDot x u) u)
  let d3 : CD R 3 := cdNeg (cdScale (2 * cdNormSq u * cdDot x v) v)
  let d4 : CD R 3 := cdNeg (cdScale (2 * cdDot x (cdMul u v)) (cdMul u v))
  change cdAdd (cdAdd d1 d3) (cdAdd a0 (cdAdd d2 d4)) = cdAdd a0 (cdAdd (cdAdd d1 d2) (cdAdd d3 d4))
  calc
    cdAdd (cdAdd d1 d3) (cdAdd a0 (cdAdd d2 d4))
      = cdAdd (cdAdd a0 (cdAdd d2 d4)) (cdAdd d1 d3) := cdAdd_comm _ _
    _ = cdAdd a0 (cdAdd (cdAdd d2 d4) (cdAdd d1 d3)) := cdAdd_assoc _ _ _
    _ = cdAdd a0 (cdAdd (cdAdd d1 d3) (cdAdd d2 d4)) := by rw [cdAdd_comm (cdAdd d2 d4)]
    _ = cdAdd a0 (cdAdd (cdAdd d1 d2) (cdAdd d3 d4)) := by
          congr 1
          exact cdAdd_four_swap d1 d3 d2 d4

/-- Symmetry of the octonion reflection: `T_{u,v}(x) = T_{v,u}(x)`. -/
theorem cd3_imag_reflection_symm {R : Type} [CommRing R] (u v x : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) :
    octRefl u v x = octRefl v u x := by
  have hvu : cdDot v u = 0 := by rw [cdDot_comm]; exact huv
  rw [cd3_imag_reflection_formula u v x hu hv huv,
      cd3_imag_reflection_formula v u x hv hu hvu]
  have hanti : cdMul v u = cdNeg (cdMul u v) := cd3_imag_anticomm v u hv hu hvu
  rw [hanti, cdDot_neg_right, cdScale_neg]
  have hneg : 2 * (-cdDot x (cdMul u v)) = -(2 * cdDot x (cdMul u v)) := by ring0
  rw [hneg, cdScale_neg_scalar, cdNeg_neg]
  have hm1 : cdNormSq v * cdNormSq u = cdNormSq u * cdNormSq v := by ring0
  have hm2 : 2 * cdNormSq v * cdNormSq u * cdDot x cdOne =
             2 * cdNormSq u * cdNormSq v * cdDot x cdOne := by ring0
  rw [hm1, hm2]
  congr 1
  let d1 : CD R 3 := cdScale (2 * cdNormSq u * cdNormSq v * cdDot x cdOne) (cdOne : CD R 3)
  let d2 : CD R 3 := cdScale (2 * cdNormSq v * cdDot x u) u
  let d3 : CD R 3 := cdScale (2 * cdNormSq u * cdDot x v) v
  let d4 : CD R 3 := cdScale (2 * cdDot x (cdMul u v)) (cdMul u v)
  change cdAdd (cdAdd d1 d2) (cdAdd d3 d4) = cdAdd (cdAdd d1 d3) (cdAdd d2 d4)
  exact cdAdd_four_swap d1 d2 d3 d4

/-- Helper: `T_{u,v}` acts as `-r₁ r₂ • I` on each of the four basis vectors `{1, u, v, uv}`. -/
private theorem octRefl_on_quat_basis0 {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) :
    octRefl u v cdOne = cdNeg (cdScale (cdNormSq u * cdNormSq v) cdOne) ∧
    octRefl u v u = cdNeg (cdScale (cdNormSq u * cdNormSq v) u) ∧
    octRefl u v v = cdNeg (cdScale (cdNormSq u * cdNormSq v) v) ∧
    octRefl u v (cdMul u v) = cdNeg (cdScale (cdNormSq u * cdNormSq v) (cdMul u v)) := by
  have hL := (cd_two_reference_consistent_all (R := R) (n := 3)).1
  have hR := (cd_two_reference_consistent_all (R := R) (n := 3)).2.1
  have h1u : cdDot cdOne u = 0 := by rw [cdDot_one_left0, hu]
  have h1v : cdDot cdOne v = 0 := by rw [cdDot_one_left0, hv]
  have h1uv : cdDot cdOne (cdMul u v) = 0 := by
    rw [cdDot_one_left0, cd3_re_mul_imag_orth u v hu hv huv]
  have huuv : cdDot u (cdMul u v) = 0 := by
    rw [cdDot_comm, hL u v u, (cd_mul_conj_self u).2, cdDot_scale_right1,
        cdDot_comm, cdDot_one_left0, hv]; ring0
  have hvuv : cdDot v (cdMul u v) = 0 := by
    rw [cdDot_comm, hR u v v, (cd_mul_conj_self v).1, cdDot_scale_right1,
        cdDot_comm, cdDot_one_left0, hu]; ring0
  have h11 : cdDot (cdOne : CD R 3) cdOne = 1 := by
    rw [cdDot_one_left0]; rfl
  have huv_norm : cdDot (cdMul u v) (cdMul u v) = cdNormSq u * cdNormSq v := by
    rw [cdDot_self, cd3_normSq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cd3_imag_reflection_formula u v cdOne hu hv huv, h11, h1u, h1v, h1uv]
    have h0a : 2 * cdNormSq v * (0 : R) = 0 := by ring0
    have h0b : 2 * cdNormSq u * (0 : R) = 0 := by ring0
    have h0c : (2 : R) * 0 = 0 := by ring0
    have h1a : 2 * cdNormSq u * cdNormSq v * 1 = 2 * (cdNormSq u * cdNormSq v) := by ring0
    rw [h0a, h0b, h0c, h1a, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_right, cdAdd_zero_right, cdAdd_zero_right,
        ← cdScale_sub_left1]
    have hf : cdNormSq u * cdNormSq v - 2 * (cdNormSq u * cdNormSq v) =
              -(cdNormSq u * cdNormSq v) := by ring0
    rw [hf, cdScale_neg_scalar]
  · rw [cd3_imag_reflection_formula u v u hu hv huv,
        cdDot_comm u cdOne, h1u, cdDot_self, huv, huuv]
    have h0a : 2 * cdNormSq u * cdNormSq v * (0 : R) = 0 := by ring0
    have h0b : 2 * cdNormSq u * (0 : R) = 0 := by ring0
    have h0c : (2 : R) * 0 = 0 := by ring0
    have h1a : 2 * cdNormSq v * cdNormSq u = 2 * (cdNormSq u * cdNormSq v) := by ring0
    rw [h0a, h0b, h0c, h1a, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_left, cdAdd_zero_right, cdAdd_zero_right,
        ← cdScale_sub_left1]
    have hf : cdNormSq u * cdNormSq v - 2 * (cdNormSq u * cdNormSq v) =
              -(cdNormSq u * cdNormSq v) := by ring0
    rw [hf, cdScale_neg_scalar]
  · rw [cd3_imag_reflection_formula u v v hu hv huv,
        cdDot_comm v cdOne, h1v, cdDot_comm v u, huv, cdDot_self, hvuv]
    have h0a : 2 * cdNormSq u * cdNormSq v * (0 : R) = 0 := by ring0
    have h0b : 2 * cdNormSq v * (0 : R) = 0 := by ring0
    have h0c : (2 : R) * 0 = 0 := by ring0
    have h1a : 2 * cdNormSq u * cdNormSq v = 2 * (cdNormSq u * cdNormSq v) := by ring0
    rw [h0a, h0b, h0c, h1a, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_right, cdAdd_zero_right, cdAdd_zero_left,
        ← cdScale_sub_left1]
    have hf : cdNormSq u * cdNormSq v - 2 * (cdNormSq u * cdNormSq v) =
              -(cdNormSq u * cdNormSq v) := by ring0
    rw [hf, cdScale_neg_scalar]
  · rw [cd3_imag_reflection_formula u v (cdMul u v) hu hv huv,
        cdDot_comm (cdMul u v) cdOne, h1uv,
        cdDot_comm (cdMul u v) u, huuv,
        cdDot_comm (cdMul u v) v, hvuv, huv_norm]
    have h0a : 2 * cdNormSq u * cdNormSq v * (0 : R) = 0 := by ring0
    have h0b : 2 * cdNormSq v * (0 : R) = 0 := by ring0
    have h0c : 2 * cdNormSq u * (0 : R) = 0 := by ring0
    rw [h0a, h0b, h0c, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_right, cdAdd_zero_left, cdAdd_zero_left,
        ← cdScale_sub_left1]
    have hf : cdNormSq u * cdNormSq v - 2 * (cdNormSq u * cdNormSq v) =
              -(cdNormSq u * cdNormSq v) := by ring0
    rw [hf, cdScale_neg_scalar]

private theorem octRefl_add0 {R : Type} [CommRing R] (u v x y : CD R 3) :
    octRefl u v (cdAdd x y) = cdAdd (octRefl u v x) (octRefl u v y) := by
  dsimp only [octRefl]
  rw [cdMul_add_left, cdMul_add_right, cdMul_add_left, cdMul_add_right, cdNeg_add]

private theorem octRefl_sub0 {R : Type} [CommRing R] (u v x y : CD R 3) :
    octRefl u v (cdSub x y) = cdSub (octRefl u v x) (octRefl u v y) := by
  dsimp only [octRefl]
  rw [cdMul_sub_left, cdMul_sub_right, cdMul_sub_left, cdMul_sub_right,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add, cdNeg_neg]

private theorem octRefl_scale0 {R : Type} [CommRing R] (u v : CD R 3) (s : R) (x : CD R 3) :
    octRefl u v (cdScale s x) = cdScale s (octRefl u v x) := by
  dsimp only [octRefl]
  rw [cdMul_scale_left, cdMul_scale_right, cdMul_scale_left, cdMul_scale_right, cdScale_neg]

/-- Helper: `T_{u,v}` acts as `-r₁ r₂ • I` on any linear combination of `{1, u, v, uv}`. -/
private theorem octRefl_on_quat_span0 {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) (c0 c1 c2 c3 : R) :
    let w := cdAdd (cdAdd (cdScale c0 cdOne) (cdScale c1 u))
                   (cdAdd (cdScale c2 v) (cdScale c3 (cdMul u v)))
    octRefl u v w = cdNeg (cdScale (cdNormSq u * cdNormSq v) w) := by
  have hb := octRefl_on_quat_basis0 u v hu hv huv
  dsimp only
  rw [octRefl_add0, octRefl_add0, octRefl_add0,
      octRefl_scale0, octRefl_scale0, octRefl_scale0, octRefl_scale0,
      hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
      cdScale_neg, cdScale_neg, cdScale_neg, cdScale_neg,
      ← cdScale_mul, ← cdScale_mul, ← cdScale_mul, ← cdScale_mul,
      ← cdNeg_add, ← cdNeg_add, ← cdNeg_add,
      cdScale_add_right, cdScale_add_right, cdScale_add_right,
      ← cdScale_mul, ← cdScale_mul, ← cdScale_mul, ← cdScale_mul]
  congr 1; congr 1
  · congr 1 <;> (congr 1; ring0)
  · congr 1 <;> (congr 1; ring0)

/-- **Octonion reflection involution:** `T_{u,v}(T_{u,v}(x)) = (‖u‖² ‖v‖²)² • x`. -/
theorem cd3_imag_reflection_involutive {R : Type} [CommRing R] (u v x : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) :
    octRefl u v (octRefl u v x) =
      cdScale ((cdNormSq u * cdNormSq v) * (cdNormSq u * cdNormSq v)) x := by
  have hf := cd3_imag_reflection_formula u v x hu hv huv
  let P : CD R 3 := cdAdd (cdAdd (cdScale (2 * cdNormSq u * cdNormSq v * cdDot x cdOne) (cdOne : CD R 3))
                                 (cdScale (2 * cdNormSq v * cdDot x u) u))
                          (cdAdd (cdScale (2 * cdNormSq u * cdDot x v) v)
                                 (cdScale (2 * cdDot x (cdMul u v)) (cdMul u v)))
  have hTP : octRefl u v P = cdNeg (cdScale (cdNormSq u * cdNormSq v) P) :=
    octRefl_on_quat_span0 u v hu hv huv _ _ _ _
  have h1 : octRefl u v (octRefl u v x) =
      octRefl u v (cdSub (cdScale (cdNormSq u * cdNormSq v) x) P) := congrArg (octRefl u v) hf
  rw [h1, octRefl_sub0, octRefl_scale0, hTP, hf]
  change cdSub (cdScale (cdNormSq u * cdNormSq v)
                 (cdSub (cdScale (cdNormSq u * cdNormSq v) x) P))
               (cdNeg (cdScale (cdNormSq u * cdNormSq v) P)) = _
  rw [cdScale_sub_right1, ← cdScale_mul,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_neg,
      cdAdd_assoc, cdAdd_comm (cdNeg (cdScale (cdNormSq u * cdNormSq v) P)),
      cdAdd_neg_cancel, cdAdd_zero_right]

private theorem cdDot_conj_conj0 {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdDot (cdConj x) (cdConj y) = cdDot x y
  | 0, _, _ => rfl
  | _ + 1, (a, b), (c, d) => by
      change cdDot (cdConj a) (cdConj c) + cdDot (cdNeg b) (cdNeg d) = cdDot a c + cdDot b d
      rw [cdDot_conj_conj0 a c, cdDot_neg_left1, cdDot_neg_right]; ring0

/-- Helper: `T_{u,v}` commutes with conjugation: `conj (T_{u,v}(conj x)) = T_{u,v}(x)`. -/
private theorem octRefl_conj_conj0 {R : Type} [CommRing R] (u v x : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) :
    cdConj (octRefl u v (cdConj x)) = octRefl u v x := by
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  have hcv : cdConj v = cdNeg v := cd_isImag_of_re_zero0 v hv
  have hcuv : cdConj (cdMul u v) = cdNeg (cdMul u v) :=
    cd_isImag_of_re_zero0 (cdMul u v) (cd3_re_mul_imag_orth u v hu hv huv)
  have hd1 : cdDot (cdConj x) cdOne = cdDot x cdOne := by
    have h := cdDot_conj_conj0 x (cdOne : CD R 3)
    rw [cdConj_one] at h
    exact h
  have hdu : cdDot (cdConj x) u = - cdDot x u := by
    have h := cdDot_conj_conj0 x u
    rw [hcu, cdDot_neg_right] at h
    have h2 := congrArg Neg.neg h
    rw [show -(-cdDot (cdConj x) u) = cdDot (cdConj x) u by ring0] at h2
    exact h2
  have hdv : cdDot (cdConj x) v = - cdDot x v := by
    have h := cdDot_conj_conj0 x v
    rw [hcv, cdDot_neg_right] at h
    have h2 := congrArg Neg.neg h
    rw [show -(-cdDot (cdConj x) v) = cdDot (cdConj x) v by ring0] at h2
    exact h2
  have hduv : cdDot (cdConj x) (cdMul u v) = - cdDot x (cdMul u v) := by
    have h := cdDot_conj_conj0 x (cdMul u v)
    rw [hcuv, cdDot_neg_right] at h
    have h2 := congrArg Neg.neg h
    rw [show -(-cdDot (cdConj x) (cdMul u v)) = cdDot (cdConj x) (cdMul u v) by ring0] at h2
    exact h2
  rw [cd3_imag_reflection_formula u v (cdConj x) hu hv huv,
      cd3_imag_reflection_formula u v x hu hv huv,
      cdConj_sub, cdConj_add, cdConj_add, cdConj_add,
      cdConj_scale, cdConj_scale, cdConj_scale, cdConj_scale, cdConj_scale,
      cdConj_involutive, cdConj_one, hcu, hcv, hcuv,
      hd1, hdu, hdv, hduv,
      cdScale_neg, cdScale_neg, cdScale_neg]
  have hs1 : 2 * cdNormSq v * (-cdDot x u) = -(2 * cdNormSq v * cdDot x u) := by ring0
  have hs2 : 2 * cdNormSq u * (-cdDot x v) = -(2 * cdNormSq u * cdDot x v) := by ring0
  have hs3 : 2 * (-cdDot x (cdMul u v)) = -(2 * cdDot x (cdMul u v)) := by ring0
  rw [hs1, hs2, hs3, cdScale_neg_scalar, cdScale_neg_scalar, cdScale_neg_scalar,
      cdNeg_neg, cdNeg_neg, cdNeg_neg]

private theorem s15OpU_pair0 {R : Type} [CommRing R] (u p q : CD R 3) :
    s15OpU u (p, q) = (cdMul u p, cdMul q u) := by
  dsimp only [s15OpU]
  rw [cdMul_pair, cdMul_zero_right, cdMul_zero_left, cdSub_zero_right, cdAdd_zero_right]

private theorem s15OpV_pair0 {R : Type} [CommRing R] (v p q : CD R 3) :
    s15OpV v (p, q) = (cdNeg (cdMul (cdConj q) v), cdMul v (cdConj p)) := by
  dsimp only [s15OpV]
  rw [cdMul_pair, cdMul_zero_left, cdMul_zero_right, cdAdd_zero_left,
      cdSub_eq_add_neg, cdAdd_zero_left]

/-- **Exact `k = 4` Cyclic Closure at `S¹⁵` (`M⁴ = (r₁ r₂)² • I₁₆`):**
    1. `M²(p, q) = (T_{u,v}(p), T_{u,v}(q))` decouples the two `8D` halves.
    2. `(L_V L_U)² = (L_U L_V)²` (`M²` is symmetric under swapping `U` and `V`).
    3. `M⁴ X = (‖u‖² ‖v‖²)² • X` — the exact order-`4` cycle `{+1, -1, +i, -i}` returns at `16D`. -/
theorem s15_cycle_op_order_four {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) (X : CD R 4) :
    s15CycleOp u v (s15CycleOp u v X) = (octRefl u v X.1, octRefl u v X.2) ∧
    s15OpV v (s15OpU u (s15OpV v (s15OpU u X))) = s15CycleOp u v (s15CycleOp u v X) ∧
    s15CycleOp u v (s15CycleOp u v (s15CycleOp u v (s15CycleOp u v X))) =
      cdScale ((cdNormSq u * cdNormSq v) * (cdNormSq u * cdNormSq v)) X := by
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  have hcv : cdConj v = cdNeg v := cd_isImag_of_re_zero0 v hv
  have hM : ∀ p q : CD R 3, s15CycleOp u v (p, q) =
      (cdNeg (cdMul u (cdMul (cdConj q) v)), cdMul (cdMul v (cdConj p)) u) := by
    intro p q
    dsimp only [s15CycleOp]
    rw [s15OpV_pair0, s15OpU_pair0, cdMul_neg_right]
  have hM2 : ∀ p q : CD R 3, s15CycleOp u v (s15CycleOp u v (p, q)) =
      (octRefl u v p, octRefl u v q) := by
    intro p q
    rw [hM p q, hM]
    apply Prod.ext
    · dsimp only [octRefl]
      repeat (first | rw [cdConj_neg] | rw [cdConj_mul] | rw [cdConj_involutive])
      rw [hcu, hcv]
      repeat (first | rw [cdMul_neg_left] | rw [cdMul_neg_right] | rw [cdNeg_neg])
    · rw [← octRefl_conj_conj0 u v q hu hv huv]
      dsimp only [octRefl]
      repeat (first | rw [cdConj_neg] | rw [cdConj_mul] | rw [cdConj_involutive])
      rw [hcu, hcv]
      repeat (first | rw [cdMul_neg_left] | rw [cdMul_neg_right] | rw [cdNeg_neg])
  have hN : ∀ p q : CD R 3, s15OpV v (s15OpU u (p, q)) =
      (cdMul (cdMul u (cdConj q)) v, cdNeg (cdMul v (cdMul (cdConj p) u))) := by
    intro p q
    rw [s15OpU_pair0, s15OpV_pair0, cdConj_mul, cdConj_mul, hcu,
        cdMul_neg_left, cdMul_neg_left, cdNeg_neg, cdMul_neg_right, cdMul_neg_right]
  have hN2 : ∀ p q : CD R 3, s15OpV v (s15OpU u (s15OpV v (s15OpU u (p, q)))) =
      (octRefl u v p, octRefl u v q) := by
    intro p q
    rw [hN p q, hN]
    apply Prod.ext
    · rw [cd3_imag_reflection_symm u v p hu hv huv,
          ← octRefl_conj_conj0 v u p hv hu (by rw [cdDot_comm]; exact huv)]
      dsimp only [octRefl]
      repeat (first | rw [cdConj_neg] | rw [cdConj_mul] | rw [cdConj_involutive])
      rw [hcu, hcv]
      repeat (first | rw [cdMul_neg_left] | rw [cdMul_neg_right] | rw [cdNeg_neg])
    · rw [cd3_imag_reflection_symm u v q hu hv huv]
      dsimp only [octRefl]
      repeat (first | rw [cdConj_neg] | rw [cdConj_mul] | rw [cdConj_involutive])
      rw [hcu, hcv]
      repeat (first | rw [cdMul_neg_left] | rw [cdMul_neg_right] | rw [cdNeg_neg])
  rcases X with ⟨p, q⟩
  refine ⟨hM2 p q, (hN2 p q).trans (hM2 p q).symm, ?_⟩
  rw [hM2 p q, hM2]
  exact Prod.ext (cd3_imag_reflection_involutive u v p hu hv huv)
                 (cd3_imag_reflection_involutive u v q hu hv huv)

private theorem s15OpU_add0 {R : Type} [CommRing R] (u : CD R 3) (X Y : CD R 4) :
    s15OpU u (cdAdd X Y) = cdAdd (s15OpU u X) (s15OpU u Y) := cdMul_add_right _ _ _

private theorem s15OpU_sub0 {R : Type} [CommRing R] (u : CD R 3) (X Y : CD R 4) :
    s15OpU u (cdSub X Y) = cdSub (s15OpU u X) (s15OpU u Y) := cdMul_sub_right _ _ _

private theorem s15OpV_add0 {R : Type} [CommRing R] (v : CD R 3) (X Y : CD R 4) :
    s15OpV v (cdAdd X Y) = cdAdd (s15OpV v X) (s15OpV v Y) := cdMul_add_right _ _ _

private theorem s15OpV_sub0 {R : Type} [CommRing R] (v : CD R 3) (X Y : CD R 4) :
    s15OpV v (cdSub X Y) = cdSub (s15OpV v X) (s15OpV v Y) := cdMul_sub_right _ _ _

private theorem s15OpU_neg0 {R : Type} [CommRing R] (u : CD R 3) (X : CD R 4) :
    s15OpU u (cdNeg X) = cdNeg (s15OpU u X) := cdMul_neg_right _ _

private theorem s15OpV_neg0 {R : Type} [CommRing R] (v : CD R 3) (X : CD R 4) :
    s15OpV v (cdNeg X) = cdNeg (s15OpV v X) := cdMul_neg_right _ _

private theorem s15OpU_scale0 {R : Type} [CommRing R] (u : CD R 3) (s : R) (X : CD R 4) :
    s15OpU u (cdScale s X) = cdScale s (s15OpU u X) := cdMul_scale_right _ _ _

private theorem s15OpV_scale0 {R : Type} [CommRing R] (v : CD R 3) (s : R) (X : CD R 4) :
    s15OpV v (cdScale s X) = cdScale s (s15OpV v X) := cdMul_scale_right _ _ _

/-- **Spectral Algebra of the `S¹⁵` Horizon (`H K = K H = 0`, `H² - K² = 4 r₁ r₂ I₁₆`,
    `H³ = 4 r₁ r₂ H`, `K³ = -4 r₁ r₂ K`):**
    The associator `H = L_U L_V + L_V L_U` and symplectic operator `K = L_U L_V - L_V L_U`
    orthogonally split `CD R 4` into the `8D` shared overlap (`H = 0, K² = -4 r₁ r₂ I`)
    and the `4D ⊕ 4D` horizon (`K = 0, H² = +4 r₁ r₂ I`). -/
theorem s15_HK_spectral_algebra {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) (X : CD R 4) :
    s15AssocOp u v (s15SympOp u v X) = cdZero ∧
    s15SympOp u v (s15AssocOp u v X) = cdZero ∧
    cdSub (s15AssocOp u v (s15AssocOp u v X)) (s15SympOp u v (s15SympOp u v X)) =
      cdScale (4 * cdNormSq u * cdNormSq v) X ∧
    s15AssocOp u v (s15AssocOp u v (s15AssocOp u v X)) =
      cdScale (4 * cdNormSq u * cdNormSq v) (s15AssocOp u v X) ∧
    s15SympOp u v (s15SympOp u v (s15SympOp u v X)) =
      cdNeg (cdScale (4 * cdNormSq u * cdNormSq v) (s15SympOp u v X)) := by
  have hMN : ∀ Y : CD R 4,
      s15OpV v (s15OpU u (s15OpV v (s15OpU u Y))) = s15CycleOp u v (s15CycleOp u v Y) :=
    fun Y => (s15_cycle_op_order_four u v hu hv huv Y).2.1
  have hUVVU : ∀ Y : CD R 4,
      s15OpU u (s15OpV v (s15OpV v (s15OpU u Y))) = cdScale (cdNormSq u * cdNormSq v) Y := by
    intro Y
    rw [(s15_halves_quarter_turn u v hu hv _).2, s15OpU_neg0, s15OpU_scale0,
        (s15_halves_quarter_turn u v hu hv _).1, cdScale_neg, cdNeg_neg, ← cdScale_mul]
    congr 1; ring0
  have hVUUV : ∀ Y : CD R 4,
      s15OpV v (s15OpU u (s15OpU u (s15OpV v Y))) = cdScale (cdNormSq u * cdNormSq v) Y := by
    intro Y
    rw [(s15_halves_quarter_turn u v hu hv _).1, s15OpV_neg0, s15OpV_scale0,
        (s15_halves_quarter_turn u v hu hv _).2, cdScale_neg, cdNeg_neg, ← cdScale_mul]
  have hHK : ∀ Y : CD R 4, s15AssocOp u v (s15SympOp u v Y) = cdZero := by
    intro Y
    dsimp only [s15AssocOp, s15SympOp]
    rw [s15OpV_sub0, s15OpU_sub0, s15OpU_sub0, s15OpV_sub0, hUVVU Y, hVUUV Y]
    change cdAdd (cdSub (s15CycleOp u v (s15CycleOp u v Y)) (cdScale (cdNormSq u * cdNormSq v) Y))
                 (cdSub (cdScale (cdNormSq u * cdNormSq v) Y)
                        (s15OpV v (s15OpU u (s15OpV v (s15OpU u Y))))) = cdZero
    rw [hMN Y, cdSub_eq_add_neg, cdSub_eq_add_neg,
        cdAdd_comm (cdScale (cdNormSq u * cdNormSq v) Y),
        cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_comm (cdNeg _), cdAdd_neg_cancel, cdAdd_zero_left]
  have hKH : ∀ Y : CD R 4, s15SympOp u v (s15AssocOp u v Y) = cdZero := by
    intro Y
    dsimp only [s15AssocOp, s15SympOp]
    rw [s15OpV_add0, s15OpU_add0, s15OpU_add0, s15OpV_add0, hUVVU Y, hVUUV Y]
    change cdSub (cdAdd (s15CycleOp u v (s15CycleOp u v Y)) (cdScale (cdNormSq u * cdNormSq v) Y))
                 (cdAdd (cdScale (cdNormSq u * cdNormSq v) Y)
                        (s15OpV v (s15OpU u (s15OpV v (s15OpU u Y))))) = cdZero
    rw [hMN Y, cdAdd_comm (cdScale (cdNormSq u * cdNormSq v) Y), cdSub_self]
  have hH2K2 : ∀ Y : CD R 4,
      cdSub (s15AssocOp u v (s15AssocOp u v Y)) (s15SympOp u v (s15SympOp u v Y)) =
        cdScale (4 * cdNormSq u * cdNormSq v) Y := by
    intro Y
    dsimp only [s15AssocOp, s15SympOp]
    rw [s15OpV_add0, s15OpU_add0, s15OpU_add0, s15OpV_add0,
        s15OpV_sub0, s15OpU_sub0, s15OpU_sub0, s15OpV_sub0,
        hUVVU Y, hVUUV Y]
    let A := s15OpU u (s15OpV v (s15OpU u (s15OpV v Y)))
    let B := s15OpV v (s15OpU u (s15OpV v (s15OpU u Y)))
    let S := cdScale (cdNormSq u * cdNormSq v) Y
    have h4 : cdScale (4 * cdNormSq u * cdNormSq v) Y = cdAdd (cdAdd S S) (cdAdd S S) := by
      dsimp only [S]
      rw [← cdScale_add_left, ← cdScale_add_left]
      congr 1; ring0
    change cdSub (cdAdd (cdAdd A S) (cdAdd S B))
                 (cdSub (cdSub A S) (cdSub S B)) = cdScale (4 * cdNormSq u * cdNormSq v) Y
    rw [h4, cdSub_eq_add_neg (cdAdd _ _), cdSub_eq_add_neg A S, cdSub_eq_add_neg S B,
        cdSub_eq_add_neg (cdAdd A (cdNeg S)), cdNeg_add, cdNeg_add, cdNeg_neg, cdNeg_neg]
    have hL1 : cdAdd (cdAdd A S) (cdAdd (cdNeg A) S) = cdAdd S S := by
      rw [cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_zero_left]
    have hR1 : cdAdd (cdAdd S B) (cdAdd S (cdNeg B)) = cdAdd S S := by
      rw [cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_zero_right]
    calc
      cdAdd (cdAdd (cdAdd A S) (cdAdd S B)) (cdAdd (cdAdd (cdNeg A) S) (cdAdd S (cdNeg B)))
        = cdAdd (cdAdd (cdAdd A S) (cdAdd (cdNeg A) S)) (cdAdd (cdAdd S B) (cdAdd S (cdNeg B))) :=
            cdAdd_four_swap _ _ _ _
      _ = cdAdd (cdAdd S S) (cdAdd S S) := by rw [hL1, hR1]
  have hH3 : s15AssocOp u v (s15AssocOp u v (s15AssocOp u v X)) =
      cdScale (4 * cdNormSq u * cdNormSq v) (s15AssocOp u v X) := by
    have h := hH2K2 (s15AssocOp u v X)
    rw [hKH X, show s15SympOp u v cdZero = cdZero by
          dsimp only [s15SympOp, s15OpU, s15OpV]
          repeat rw [cdMul_zero_right]
          exact cdSub_self _,
        cdSub_zero_right] at h
    exact h
  have hK3 : s15SympOp u v (s15SympOp u v (s15SympOp u v X)) =
      cdNeg (cdScale (4 * cdNormSq u * cdNormSq v) (s15SympOp u v X)) := by
    have h := hH2K2 (s15SympOp u v X)
    rw [hHK X, show s15AssocOp u v cdZero = cdZero by
          dsimp only [s15AssocOp, s15OpU, s15OpV]
          repeat rw [cdMul_zero_right]
          exact cdAdd_zero_left _,
        cdSub_eq_add_neg, cdAdd_zero_left] at h
    have h' := congrArg cdNeg h
    rw [cdNeg_neg] at h'
    exact h'
  exact ⟨hHK X, hKH X, hH2K2 X, hH3, hK3⟩

/-- **Four `S³` Quadrants of the Higher-Dimensional `S¹` (`+1, -1, +i, -i`):**
    For purely imaginary orthogonal `u, v` with equal norm `r = ‖u‖² = ‖v‖²`:
    1. **Quadrant `+1` (`ker L_A`, `A = (u, v)`):** `M X = +r • X`, `H X = +2r • X`, `K X = 0`.
    2. **Quadrant `-1` (`ker L_{A'}`, `A' = (u, -v)`):** `M X = -r • X`, `H X = -2r • X`, `K X = 0`.
    3. **Quadrants `+i, -i` (the two `4D` quaternion halves `(H_{u,v}, 0)` and `(0, H_{u,v})`):**
       `M` swaps `(p, 0) ↔ (0, q)` with `M² X = -r² • X` (exact quarter-turn `J`). -/
theorem s15_four_s3_quadrants {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) (hEq : cdNormSq u = cdNormSq v) :
    (∀ X : CD R 4, cdMul (u, v) X = cdZero →
      s15CycleOp u v X = cdScale (cdNormSq u) X ∧
      s15AssocOp u v X = cdScale (2 * cdNormSq u) X ∧
      s15SympOp u v X = cdZero) ∧
    (∀ X : CD R 4, cdMul (u, cdNeg v) X = cdZero →
      s15CycleOp u v X = cdNeg (cdScale (cdNormSq u) X) ∧
      s15AssocOp u v X = cdNeg (cdScale (2 * cdNormSq u) X) ∧
      s15SympOp u v X = cdZero) ∧
    (∀ a0 a1 a2 a3 b0 b1 b2 b3 : R,
      let p : CD R 3 := cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                              (cdAdd (cdScale a2 v) (cdScale a3 (cdMul u v)))
      let q : CD R 3 := cdAdd (cdAdd (cdScale b0 cdOne) (cdScale b1 u))
                              (cdAdd (cdScale b2 v) (cdScale b3 (cdMul u v)))
      s15CycleOp u v (p, cdZero) = (cdZero, cdMul (cdMul v (cdConj p)) u) ∧
      s15CycleOp u v (cdZero, q) = (cdNeg (cdMul u (cdMul (cdConj q) v)), cdZero) ∧
      s15CycleOp u v (s15CycleOp u v (p, q)) = cdNeg (cdScale (cdNormSq u * cdNormSq u) (p, q))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hAX
    have hsplit : cdAdd (s15OpU u X) (s15OpV v X) = cdZero := by
      dsimp only [s15OpU, s15OpV]
      rw [← cdMul_add_left]
      let uv4 : CD R 4 := (u, v)
      have huv_add : cdAdd ((u, cdZero) : CD R 4) (cdZero, v) = uv4 := by
        change (cdAdd u cdZero, cdAdd cdZero v) = (u, v)
        exact Prod.ext (cdAdd_zero_right u) (cdAdd_zero_left v)
      rw [huv_add, hAX]
    have hVX : s15OpV v X = cdNeg (s15OpU u X) := by
      have h1 := congrArg (fun w => cdAdd (cdNeg (s15OpU u X)) w) hsplit
      rw [← cdAdd_assoc, cdAdd_comm (cdNeg _) (s15OpU u X), cdAdd_neg_cancel,
          cdAdd_zero_left, cdAdd_zero_right] at h1
      exact h1
    have hUX : s15OpU u X = cdNeg (s15OpV v X) := by
      rw [hVX, cdNeg_neg]
    have hM : s15CycleOp u v X = cdScale (cdNormSq u) X := by
      dsimp only [s15CycleOp]
      rw [hVX, s15OpU_neg0, (s15_halves_quarter_turn u v hu hv X).1, cdNeg_neg]
    have hN : s15OpV v (s15OpU u X) = cdScale (cdNormSq u) X := by
      rw [hUX, s15OpV_neg0, (s15_halves_quarter_turn u v hu hv X).2, hEq, cdNeg_neg]
    refine ⟨hM, ?_, ?_⟩
    · dsimp only [s15AssocOp]
      change cdAdd (s15CycleOp u v X) (s15OpV v (s15OpU u X)) = cdScale (2 * cdNormSq u) X
      rw [hM, hN, ← cdScale_add_left]
      congr 1; ring0
    · dsimp only [s15SympOp]
      change cdSub (s15CycleOp u v X) (s15OpV v (s15OpU u X)) = cdZero
      rw [hM, hN, cdSub_self]
  · intro X hApX
    have hsplit : cdSub (s15OpU u X) (s15OpV v X) = cdZero := by
      dsimp only [s15OpU, s15OpV]
      rw [← cdMul_sub_left]
      let uv4n : CD R 4 := (u, cdNeg v)
      have huv_sub : cdSub ((u, cdZero) : CD R 4) (cdZero, v) = uv4n := by
        change (cdSub u cdZero, cdSub cdZero v) = (u, cdNeg v)
        exact Prod.ext (cdSub_zero_right u)
          (by change cdSub cdZero v = cdNeg v; rw [cdSub_eq_add_neg, cdAdd_zero_left])
      rw [huv_sub, hApX]
    have hVX : s15OpV v X = s15OpU u X := by
      have h1 := congrArg (fun w => cdAdd w (s15OpV v X)) hsplit
      rw [cdSub_eq_add_neg, cdAdd_assoc, cdAdd_comm (cdNeg _) (s15OpV v X), cdAdd_neg_cancel,
          cdAdd_zero_right, cdAdd_zero_left] at h1
      exact h1.symm
    have hM : s15CycleOp u v X = cdNeg (cdScale (cdNormSq u) X) := by
      dsimp only [s15CycleOp]
      rw [hVX, (s15_halves_quarter_turn u v hu hv X).1]
    have hN : s15OpV v (s15OpU u X) = cdNeg (cdScale (cdNormSq u) X) := by
      rw [← hVX, (s15_halves_quarter_turn u v hu hv X).2, hEq]
    refine ⟨hM, ?_, ?_⟩
    · dsimp only [s15AssocOp]
      change cdAdd (s15CycleOp u v X) (s15OpV v (s15OpU u X)) = cdNeg (cdScale (2 * cdNormSq u) X)
      rw [hM, hN, ← cdNeg_add, ← cdScale_add_left]
      congr 2; ring0
    · dsimp only [s15SympOp]
      change cdSub (s15CycleOp u v X) (s15OpV v (s15OpU u X)) = cdZero
      rw [hM, hN, cdSub_self]
  · intro a0 a1 a2 a3 b0 b1 b2 b3
    let p : CD R 3 := cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                            (cdAdd (cdScale a2 v) (cdScale a3 (cdMul u v)))
    let q : CD R 3 := cdAdd (cdAdd (cdScale b0 cdOne) (cdScale b1 u))
                            (cdAdd (cdScale b2 v) (cdScale b3 (cdMul u v)))
    have hTp : octRefl u v p = cdNeg (cdScale (cdNormSq u * cdNormSq v) p) :=
      octRefl_on_quat_span0 u v hu hv huv a0 a1 a2 a3
    have hTq : octRefl u v q = cdNeg (cdScale (cdNormSq u * cdNormSq v) q) :=
      octRefl_on_quat_span0 u v hu hv huv b0 b1 b2 b3
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s15CycleOp]
      rw [s15OpV_pair0, s15OpU_pair0, cdConj_zero, cdMul_zero_left, cdNeg_zero, cdMul_zero_right]
    · dsimp only [s15CycleOp]
      rw [s15OpV_pair0, s15OpU_pair0, cdConj_zero, cdMul_zero_right, cdMul_zero_left, cdMul_neg_right]
    · rw [(s15_cycle_op_order_four u v hu hv huv (p, q)).1, hTp, hTq, hEq]
      rfl

/-- **Master `S¹ ↔ S¹⁵` Operator Identity (Exact over ANY Commutative Ring `R`):**
    For any purely imaginary orthogonal `u, v` with equal norm `r = ‖u‖² = ‖v‖²`,
    any two `S¹` points `z = (a, b)`, `w = (c, d) ∈ CD R 1`, and ANY `16D` state `X ∈ CD R 4`:
    `2 • (conj(ι z) * (ι w * X)) = (2 r ⟨z, w⟩) • X - Im(z w) • H(X) - ω(z, w) • K(X)`,
    where `⟨z, w⟩ = Re(z̄ w)`, `ω(z, w) = Im(z̄ w)` is the canonical `S¹` symplectic form,
    and `Im(z w) = a d + b c` is the Hopf phase. -/
theorem s1_s15_master_operator_identity {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hEq : cdNormSq u = cdNormSq v)
    (z w : CD R 1) (X : CD R 4) :
    cdScale 2 (cdMul (cdConj (s15Embed u v z)) (cdMul (s15Embed u v w) X)) =
      cdSub (cdScale (2 * cdNormSq u * (z.1 * w.1 + z.2 * w.2)) X)
        (cdAdd (cdScale (z.1 * w.2 + z.2 * w.1) (s15AssocOp u v X))
               (cdScale (z.1 * w.2 - z.2 * w.1) (s15SympOp u v X))) := by
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  have hdecom : ∀ t : CD R 1,
      s15Embed u v t = cdAdd (cdScale t.1 (u, cdZero)) (cdScale t.2 (cdZero, v)) := by
    intro t
    apply Prod.ext
    · change cdScale t.1 u = cdAdd (cdScale t.1 u) (cdScale t.2 cdZero)
      rw [cdScale_cdZero, cdAdd_zero_right]
    · change cdScale t.2 v = cdAdd (cdScale t.1 cdZero) (cdScale t.2 v)
      rw [cdScale_cdZero, cdAdd_zero_left]
  have hconjZ : cdConj (s15Embed u v z) = cdNeg (s15Embed u v z) := by
    apply Prod.ext
    · change cdConj (cdScale z.1 u) = cdNeg (cdScale z.1 u)
      rw [cdConj_scale, hcu, cdScale_neg]
    · rfl
  have hprod :
      cdMul (cdConj (s15Embed u v z)) (cdMul (s15Embed u v w) X) =
        cdSub (cdScale (cdNormSq u * (z.1 * w.1 + z.2 * w.2)) X)
          (cdAdd (cdScale (z.1 * w.2) (s15OpU u (s15OpV v X)))
                 (cdScale (z.2 * w.1) (s15OpV v (s15OpU u X)))) := by
    rw [hconjZ, cdMul_neg_left, hdecom z, hdecom w]
    rw [cdMul_add_left, cdMul_scale_left, cdMul_scale_left,
        cdMul_add_left, cdMul_scale_left, cdMul_scale_left,
        cdMul_add_right, cdMul_add_right,
        cdMul_scale_right, cdMul_scale_right, cdMul_scale_right, cdMul_scale_right]
    change cdNeg (cdAdd (cdScale z.1 (cdAdd (cdScale w.1 (s15OpU u (s15OpU u X)))
                                            (cdScale w.2 (s15OpU u (s15OpV v X)))))
                        (cdScale z.2 (cdAdd (cdScale w.1 (s15OpV v (s15OpU u X)))
                                            (cdScale w.2 (s15OpV v (s15OpV v X)))))) = _
    rw [(s15_halves_quarter_turn u v hu hv X).1,
        (s15_halves_quarter_turn u v hu hv X).2, hEq]
    rw [cdScale_add_right, cdScale_add_right,
        cdScale_neg, cdScale_neg, cdScale_neg, cdScale_neg,
        ← cdScale_mul, ← cdScale_mul, ← cdScale_mul, ← cdScale_mul,
        ← cdScale_mul, ← cdScale_mul,
        cdNeg_add, cdNeg_add, cdNeg_add, cdNeg_neg, cdNeg_neg]
    rw [cdAdd_comm (cdNeg (cdScale (z.2 * w.1) _)) (cdScale (z.2 * w.2 * cdNormSq v) X)]
    rw [cdAdd_four_swap, ← cdScale_add_left, ← cdNeg_add, ← cdSub_eq_add_neg]
    congr 1
    congr 1; ring0
  rw [hprod, cdScale_sub_right1, ← cdScale_mul, cdScale_add_right, ← cdScale_mul, ← cdScale_mul]
  congr 1
  · congr 1; ring0
  · dsimp only [s15AssocOp, s15SympOp]
    rw [cdScale_add_right, cdScale_sub_right1, cdSub_eq_add_neg,
        cdAdd_four_swap, ← cdScale_add_left, ← cdScale_neg_scalar, ← cdScale_add_left]
    congr 1
    · congr 1; ring0
    · congr 1; ring0

/-- **Exact `S¹` Quarter-Turn Conservation Across the Entire `S¹⁵` Circle (`ALL z ∈ CD R 1`):**
    For any purely imaginary orthogonal `u, v` with equal norm `r = ‖u‖² = ‖v‖²`,
    ANY `z ∈ CD R 1`, and ANY `16D` state `X ∈ CD R 4`:
    1. `conj(ι z) * (ι z * X) + conj(ι (Jz)) * (ι (Jz) * X) = (2 r ‖z‖²) • X`
    2. `‖ι(z) * X‖² + ‖ι(Jz) * X‖² = 2 r ‖z‖² ‖X‖²`.
    At `z = (1, 1)` this recovers the complementary zero-divisor pair `(A, -A')`;
    at `z = (1, 0)` it recovers the pure octonion axes `(U, V)`. -/
theorem s1_quarter_turn_conserves_s15 {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hEq : cdNormSq u = cdNormSq v)
    (z : CD R 1) (X : CD R 4) :
    cdAdd (cdMul (cdConj (s15Embed u v z)) (cdMul (s15Embed u v z) X))
          (cdMul (cdConj (s15Embed u v (s1QuarterTurn z)))
                 (cdMul (s15Embed u v (s1QuarterTurn z)) X)) =
      cdScale (2 * cdNormSq u * cdNormSq z) X ∧
    cdNormSq (cdMul (s15Embed u v z) X) +
      cdNormSq (cdMul (s15Embed u v (s1QuarterTurn z)) X) =
      2 * cdNormSq u * cdNormSq z * cdNormSq X := by
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  have hdiag : ∀ t : CD R 1,
      cdMul (cdConj (s15Embed u v t)) (cdMul (s15Embed u v t) X) =
        cdSub (cdScale (cdNormSq u * cdNormSq t) X) (cdScale (t.1 * t.2) (s15AssocOp u v X)) := by
    intro t
    have hdecom : s15Embed u v t = cdAdd (cdScale t.1 (u, cdZero)) (cdScale t.2 (cdZero, v)) := by
      apply Prod.ext
      · change cdScale t.1 u = cdAdd (cdScale t.1 u) (cdScale t.2 cdZero)
        rw [cdScale_cdZero, cdAdd_zero_right]
      · change cdScale t.2 v = cdAdd (cdScale t.1 cdZero) (cdScale t.2 v)
        rw [cdScale_cdZero, cdAdd_zero_left]
    have hconjT : cdConj (s15Embed u v t) = cdNeg (s15Embed u v t) := by
      apply Prod.ext
      · change cdConj (cdScale t.1 u) = cdNeg (cdScale t.1 u)
        rw [cdConj_scale, hcu, cdScale_neg]
      · rfl
    rw [hconjT, cdMul_neg_left, hdecom,
        cdMul_add_left, cdMul_scale_left, cdMul_scale_left,
        cdMul_add_left, cdMul_scale_left, cdMul_scale_left,
        cdMul_add_right, cdMul_add_right,
        cdMul_scale_right, cdMul_scale_right, cdMul_scale_right, cdMul_scale_right]
    change cdNeg (cdAdd (cdScale t.1 (cdAdd (cdScale t.1 (s15OpU u (s15OpU u X)))
                                            (cdScale t.2 (s15OpU u (s15OpV v X)))))
                        (cdScale t.2 (cdAdd (cdScale t.1 (s15OpV v (s15OpU u X)))
                                            (cdScale t.2 (s15OpV v (s15OpV v X)))))) = _
    rw [(s15_halves_quarter_turn u v hu hv X).1,
        (s15_halves_quarter_turn u v hu hv X).2, hEq]
    rw [cdScale_add_right, cdScale_add_right,
        cdScale_neg, cdScale_neg, cdScale_neg, cdScale_neg,
        ← cdScale_mul, ← cdScale_mul, ← cdScale_mul, ← cdScale_mul,
        ← cdScale_mul, ← cdScale_mul,
        cdNeg_add, cdNeg_add, cdNeg_add, cdNeg_neg, cdNeg_neg]
    rw [cdAdd_comm (cdNeg (cdScale (t.2 * t.1) _)) (cdScale (t.2 * t.2 * cdNormSq v) X)]
    rw [cdAdd_four_swap, ← cdScale_add_left, ← cdNeg_add, ← cdSub_eq_add_neg]
    have hcomm : t.2 * t.1 = t.1 * t.2 := by ring0
    rw [hcomm, ← cdScale_add_right]
    congr 1; congr 1
    dsimp only [cdNormSq]; ring0
  have h1 : cdAdd (cdMul (cdConj (s15Embed u v z)) (cdMul (s15Embed u v z) X))
                  (cdMul (cdConj (s15Embed u v (s1QuarterTurn z)))
                         (cdMul (s15Embed u v (s1QuarterTurn z)) X)) =
            cdScale (2 * cdNormSq u * cdNormSq z) X := by
    rw [hdiag z, hdiag (s1QuarterTurn z)]
    have hnormJ : cdNormSq (s1QuarterTurn z) = cdNormSq z := by
      dsimp only [s1QuarterTurn, cdNormSq]; ring0
    have hprodJ : (s1QuarterTurn z).1 * (s1QuarterTurn z).2 = -(z.1 * z.2) := by
      dsimp only [s1QuarterTurn]; ring0
    rw [hnormJ, hprodJ, cdScale_neg_scalar,
        cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_neg,
        cdAdd_four_swap, ← cdScale_add_left,
        cdAdd_comm (cdNeg _), cdAdd_neg_cancel, cdAdd_zero_right]
    congr 1; ring0
  refine ⟨h1, ?_⟩
  have hL := (cd_two_reference_consistent_all (R := R) (n := 4)).1
  have hd := congrArg (cdDot X) h1
  rw [cdDot_add_right1, cdDot_scale_right1, cdDot_self] at hd
  have hn1 : cdDot X (cdMul (cdConj (s15Embed u v z)) (cdMul (s15Embed u v z) X)) =
      cdNormSq (cdMul (s15Embed u v z) X) := by
    rw [← hL, cdDot_self]
  have hn2 : cdDot X (cdMul (cdConj (s15Embed u v (s1QuarterTurn z)))
                            (cdMul (s15Embed u v (s1QuarterTurn z)) X)) =
      cdNormSq (cdMul (s15Embed u v (s1QuarterTurn z)) X) := by
    rw [← hL, cdDot_self]
  rw [hn1, hn2] at hd
  exact hd

/-- Octonion associator `[a, b, c] = (ab)c - a(bc)` in `CD R 3`. -/
def octAssoc {R : Type} [CommRing R] (a b c : CD R 3) : CD R 3 :=
  cdSub (cdMul (cdMul a b) c) (cdMul a (cdMul b c))

/-- **Direct Bridge from `8D` Grouping to `16D` Interference (`H(p, q) = ([u, q̄, v], [v, p̄, u])`):**
    The `16D` interference operator `H = L_U L_V + L_V L_U` is literally the `8D` octonion
    associator acting on each half. -/
theorem s15_assocOp_eq_octAssoc {R : Type} [CommRing R] (u v p q : CD R 3)
    (hu : cdRe u = 0) :
    s15AssocOp u v (p, q) = (octAssoc u (cdConj q) v, octAssoc v (cdConj p) u) := by
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  dsimp only [s15AssocOp, octAssoc]
  rw [s15OpV_pair0, s15OpU_pair0, s15OpU_pair0, s15OpV_pair0,
      cdConj_mul, cdConj_mul, hcu,
      cdMul_neg_left, cdMul_neg_left, cdNeg_neg,
      cdMul_neg_right, cdMul_neg_right, cdMul_neg_right]
  apply Prod.ext
  · change cdAdd (cdNeg (cdMul u (cdMul (cdConj q) v))) (cdMul (cdMul u (cdConj q)) v) =
           cdSub (cdMul (cdMul u (cdConj q)) v) (cdMul u (cdMul (cdConj q) v))
    rw [cdAdd_comm, ← cdSub_eq_add_neg]
  · change cdAdd (cdMul (cdMul v (cdConj p)) u) (cdNeg (cdMul v (cdMul (cdConj p) u))) =
           cdSub (cdMul (cdMul v (cdConj p)) u) (cdMul v (cdMul (cdConj p) u))
    rw [← cdSub_eq_add_neg]

/-- **Blind Reference-Line Recovery at `S¹⁵` (Operational Return to `S¹`):**
    Given only two `90°`-paired readings `Y = ι(z) X` and `Z = ι(Jz) X` — with BOTH the
    observer angle `z = (a, b)` and the `16D` state `X` unknown — applying `P = L_U` and
    `Q = L_V` isolates `C = QY + PZ = a • H(X)` and `D = PY - QZ = b • H(X)`. -/
theorem s15_pair_recovers_reference_line {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hEq : cdNormSq u = cdNormSq v)
    (z : CD R 1) (X : CD R 4) :
    let Y := cdMul (s15Embed u v z) X
    let Z := cdMul (s15Embed u v (s1QuarterTurn z)) X
    cdAdd (s15OpV v Y) (s15OpU u Z) = cdScale z.1 (s15AssocOp u v X) ∧
    cdSub (s15OpU u Y) (s15OpV v Z) = cdScale z.2 (s15AssocOp u v X) := by
  have hdecom (t : CD R 1) : cdMul (s15Embed u v t) X =
      cdAdd (cdScale t.1 (s15OpU u X)) (cdScale t.2 (s15OpV v X)) := by
    have h0 : s15Embed u v t = cdAdd (cdScale t.1 (u, cdZero)) (cdScale t.2 (cdZero, v)) := by
      apply Prod.ext
      · change cdScale t.1 u = cdAdd (cdScale t.1 u) (cdScale t.2 cdZero)
        rw [cdScale_cdZero, cdAdd_zero_right]
      · change cdScale t.2 v = cdAdd (cdScale t.1 cdZero) (cdScale t.2 v)
        rw [cdScale_cdZero, cdAdd_zero_left]
    rw [h0, cdMul_add_left, cdMul_scale_left, cdMul_scale_left]
    rfl
  obtain ⟨hp, hq⟩ := s15_halves_quarter_turn u v hu hv X
  rw [hEq] at hp
  dsimp only [s15OpU, s15OpV] at hp hq
  dsimp only
  rw [hdecom z, hdecom (s1QuarterTurn z)]
  simp only [s1QuarterTurn, s15AssocOp, s15OpU, s15OpV, cdMul_add_right,
    cdMul_scale_right, cdMul_neg_right, hp, hq, cdScale_neg_scalar, cdScale_add_right]
  constructor
  · rw [cdAdd_comm (cdNeg _), cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_zero_right, cdAdd_comm]
  · rw [cdSub_eq_add_neg, cdNeg_add, cdNeg_neg, cdAdd_comm _ (cdNeg _),
        cdAdd_four_swap, cdAdd_neg_cancel, cdAdd_zero_left]

private theorem cdNormSq_cd1 {R : Type} [CommRing R] (z : CD R 1) :
    cdNormSq z = z.1 * z.1 + z.2 * z.2 := rfl

/-- **Blind Hopf Double-Angle Readout (`(‖C‖² - ‖D‖², 2⟨C, D⟩) = ‖HX‖² • z²`):**
    From raw observations `(Y, Z)` alone, the quadratic readout extracts the exact Hopf
    double-angle coordinates `(a² - b², 2ab) = (cos 2θ, sin 2θ)` weighted by `‖H(X)‖²` —
    which is nonzero precisely on the horizon subspace where single-view blindness occurs. -/
theorem s15_pair_recovers_hopf_double_angle {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hEq : cdNormSq u = cdNormSq v)
    (z : CD R 1) (X : CD R 4) :
    let Y := cdMul (s15Embed u v z) X
    let Z := cdMul (s15Embed u v (s1QuarterTurn z)) X
    let C := cdAdd (s15OpV v Y) (s15OpU u Z)
    let D := cdSub (s15OpU u Y) (s15OpV v Z)
    cdNormSq C - cdNormSq D = (z.1 * z.1 - z.2 * z.2) * cdNormSq (s15AssocOp u v X) ∧
    2 * cdDot C D = (2 * z.1 * z.2) * cdNormSq (s15AssocOp u v X) ∧
    cdNormSq C + cdNormSq D = cdNormSq z * cdNormSq (s15AssocOp u v X) := by
  obtain ⟨hC, hD⟩ := s15_pair_recovers_reference_line u v hu hv hEq z X
  dsimp only
  rw [hC, hD, ← cdDot_self, ← cdDot_self,
      cdDot_scale_left1, cdDot_scale_right1,
      cdDot_scale_left1, cdDot_scale_right1,
      cdDot_scale_left1, cdDot_scale_right1, cdDot_self]
  refine ⟨?_, ?_, ?_⟩
  · ring0
  · ring0
  · rw [cdNormSq_cd1 z]; ring0

private theorem cdDot_sub_right1 {R : Type} [CommRing R] {n : Nat} (a b c : CD R n) :
    cdDot a (cdSub b c) = cdDot a b - cdDot a c := by
  rw [cdDot_comm, cdDot_sub_left1, cdDot_comm b a, cdDot_comm c a]

private theorem cdNormSq_sub_polar0 {R : Type} [CommRing R] {n : Nat} (a b : CD R n) :
    cdNormSq (cdSub a b) = cdNormSq a - 2 * cdDot a b + cdNormSq b := by
  rw [← cdDot_self, cdDot_sub_left1, cdDot_sub_right1, cdDot_sub_right1,
      cdDot_self, cdDot_self, cdDot_comm b a]
  ring0

private theorem s15_opU_adj0 {R : Type} [CommRing R] (u : CD R 3) (hu : cdRe u = 0)
    (A B : CD R 4) : cdDot (s15OpU u A) B = - cdDot A (s15OpU u B) := by
  have hL4 := (cd_two_reference_consistent_all (R := R) (n := 4)).1
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  let U : CD R 4 := (u, cdZero)
  have hUconj : cdConj U = cdNeg U := by
    change (cdConj u, cdNeg (cdZero : CD R 3)) = (cdNeg u, cdNeg (cdZero : CD R 3))
    rw [hcu]
  change cdDot (cdMul U A) B = - cdDot A (cdMul U B)
  rw [hL4 U A B, hUconj, cdMul_neg_left, cdDot_neg_right]

private theorem s15_opV_adj0 {R : Type} [CommRing R] (v : CD R 3)
    (A B : CD R 4) : cdDot (s15OpV v A) B = - cdDot A (s15OpV v B) := by
  have hL4 := (cd_two_reference_consistent_all (R := R) (n := 4)).1
  let V : CD R 4 := (cdZero, v)
  have hVconj : cdConj V = cdNeg V := by
    change (cdConj (cdZero : CD R 3), cdNeg v) = (cdNeg (cdZero : CD R 3), cdNeg v)
    rw [cdConj_zero, cdNeg_zero]
  change cdDot (cdMul V A) B = - cdDot A (cdMul V B)
  rw [hL4 V A B, hVconj, cdMul_neg_left, cdDot_neg_right]

private theorem s15_HK_norm_pythag0 {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) (hEq : cdNormSq u = cdNormSq v)
    (X : CD R 4) :
    cdDot X (s15SympOp u v X) = 0 ∧
    cdNormSq (s15SympOp u v X) =
      4 * cdNormSq u * cdNormSq u * cdNormSq X - cdNormSq (s15AssocOp u v X) := by
  have hPQ_adj : ∀ A B : CD R 4,
      cdDot (s15OpU u (s15OpV v A)) B = cdDot A (s15OpV v (s15OpU u B)) := by
    intro A B
    rw [s15_opU_adj0 u hu, s15_opV_adj0 v]; ring0
  have hQP_adj : ∀ A B : CD R 4,
      cdDot (s15OpV v (s15OpU u A)) B = cdDot A (s15OpU u (s15OpV v B)) := by
    intro A B
    rw [s15_opV_adj0 v, s15_opU_adj0 u hu]; ring0
  have hH_symm : ∀ A B : CD R 4, cdDot (s15AssocOp u v A) B = cdDot A (s15AssocOp u v B) := by
    intro A B
    dsimp only [s15AssocOp]
    rw [cdDot_add_left1, cdDot_add_right1, hPQ_adj, hQP_adj]; ring0
  have hK_skew : ∀ A B : CD R 4, cdDot (s15SympOp u v A) B = - cdDot A (s15SympOp u v B) := by
    intro A B
    dsimp only [s15SympOp]
    rw [cdDot_sub_left1, cdDot_sub_right1, hPQ_adj, hQP_adj]; ring0
  have hXK : cdDot X (s15SympOp u v X) = 0 := by
    dsimp only [s15SympOp]
    rw [cdDot_sub_right1, cdDot_comm X (s15OpU u _), s15_opU_adj0 u hu,
        cdDot_comm X (s15OpV v _), s15_opV_adj0 v, cdDot_comm (s15OpV v (s15OpU u X)) X]
    ring0
  refine ⟨hXK, ?_⟩
  have hspec := (s15_HK_spectral_algebra u v hu hv huv X).2.2.1
  rw [hEq] at hspec
  have hdot := congrArg (cdDot X) hspec
  rw [cdDot_sub_right1, cdDot_scale_right1, cdDot_self, ← hH_symm, cdDot_self] at hdot
  have hK2 : cdDot X (s15SympOp u v (s15SympOp u v X)) = - cdNormSq (s15SympOp u v X) := by
    have hk := hK_skew (s15SympOp u v X) X
    rw [cdDot_comm (s15SympOp u v (s15SympOp u v X)) X] at hk
    rw [hk, cdDot_self]
  rw [hK2, ← hEq] at hdot
  have hfin : cdNormSq (s15AssocOp u v X) + cdNormSq (s15SympOp u v X) =
              4 * cdNormSq u * cdNormSq u * cdNormSq X := by
    calc
      cdNormSq (s15AssocOp u v X) + cdNormSq (s15SympOp u v X)
        = cdNormSq (s15AssocOp u v X) - -cdNormSq (s15SympOp u v X) := by ring0
      _ = 4 * cdNormSq u * cdNormSq u * cdNormSq X := hdot
  calc
    cdNormSq (s15SympOp u v X)
      = (cdNormSq (s15AssocOp u v X) + cdNormSq (s15SympOp u v X)) - cdNormSq (s15AssocOp u v X) := by
          ring0
    _ = 4 * cdNormSq u * cdNormSq u * cdNormSq X - cdNormSq (s15AssocOp u v X) := by rw [hfin]

private theorem s15_pair_cross_op0 {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hEq : cdNormSq u = cdNormSq v)
    (z w : CD R 1) (X : CD R 4) :
    cdAdd (cdMul (cdConj (s15Embed u v w)) (cdMul (s15Embed u v z) X))
          (cdMul (cdConj (s15Embed u v (s1QuarterTurn w)))
                 (cdMul (s15Embed u v (s1QuarterTurn z)) X)) =
      cdSub (cdScale (2 * cdNormSq u * (w.1 * z.1 + w.2 * z.2)) X)
            (cdScale (w.1 * z.2 - w.2 * z.1) (s15SympOp u v X)) := by
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  have hdecom : ∀ t : CD R 1,
      s15Embed u v t = cdAdd (cdScale t.1 (u, cdZero)) (cdScale t.2 (cdZero, v)) := by
    intro t
    apply Prod.ext
    · change cdScale t.1 u = cdAdd (cdScale t.1 u) (cdScale t.2 cdZero)
      rw [cdScale_cdZero, cdAdd_zero_right]
    · change cdScale t.2 v = cdAdd (cdScale t.1 cdZero) (cdScale t.2 v)
      rw [cdScale_cdZero, cdAdd_zero_left]
  have hconjE : ∀ t : CD R 1, cdConj (s15Embed u v t) = cdNeg (s15Embed u v t) := by
    intro t
    apply Prod.ext
    · change cdConj (cdScale t.1 u) = cdNeg (cdScale t.1 u)
      rw [cdConj_scale, hcu, cdScale_neg]
    · rfl
  have hprod : ∀ a b : CD R 1,
      cdMul (cdConj (s15Embed u v a)) (cdMul (s15Embed u v b) X) =
        cdSub (cdScale (cdNormSq u * (a.1 * b.1 + a.2 * b.2)) X)
          (cdAdd (cdScale (a.1 * b.2) (s15OpU u (s15OpV v X)))
                 (cdScale (a.2 * b.1) (s15OpV v (s15OpU u X)))) := by
    intro a b
    rw [hconjE a, cdMul_neg_left, hdecom a, hdecom b,
        cdMul_add_left, cdMul_scale_left, cdMul_scale_left,
        cdMul_add_left, cdMul_scale_left, cdMul_scale_left,
        cdMul_add_right, cdMul_add_right,
        cdMul_scale_right, cdMul_scale_right, cdMul_scale_right, cdMul_scale_right]
    change cdNeg (cdAdd (cdScale a.1 (cdAdd (cdScale b.1 (s15OpU u (s15OpU u X)))
                                            (cdScale b.2 (s15OpU u (s15OpV v X)))))
                        (cdScale a.2 (cdAdd (cdScale b.1 (s15OpV v (s15OpU u X)))
                                            (cdScale b.2 (s15OpV v (s15OpV v X)))))) = _
    rw [(s15_halves_quarter_turn u v hu hv X).1,
        (s15_halves_quarter_turn u v hu hv X).2, hEq,
        cdScale_add_right, cdScale_add_right,
        cdScale_neg, cdScale_neg, cdScale_neg, cdScale_neg,
        ← cdScale_mul, ← cdScale_mul, ← cdScale_mul, ← cdScale_mul,
        ← cdScale_mul, ← cdScale_mul,
        cdNeg_add, cdNeg_add, cdNeg_add, cdNeg_neg, cdNeg_neg,
        cdAdd_comm (cdNeg (cdScale (a.2 * b.1) _)) (cdScale (a.2 * b.2 * cdNormSq v) X),
        cdAdd_four_swap, ← cdScale_add_left, ← cdNeg_add, ← cdSub_eq_add_neg]
    congr 1; congr 1; ring0
  rw [hprod w z, hprod (s1QuarterTurn w) (s1QuarterTurn z)]
  dsimp only [s1QuarterTurn, s15SympOp]
  have hs1 : cdNormSq u * (-w.2 * -z.2 + w.1 * z.1) = cdNormSq u * (w.1 * z.1 + w.2 * z.2) := by
    ring0
  have hs2 : -w.2 * z.1 = -(w.2 * z.1) := by ring0
  have hs3 : w.1 * -z.2 = -(w.1 * z.2) := by ring0
  rw [hs1, hs2, hs3, cdScale_neg_scalar, cdScale_neg_scalar,
      cdSub_eq_add_neg, cdSub_eq_add_neg, cdNeg_add, cdNeg_add, cdNeg_neg, cdNeg_neg,
      cdAdd_four_swap, ← cdScale_add_left]
  have hcoeff : cdNormSq u * (w.1 * z.1 + w.2 * z.2) + cdNormSq u * (w.1 * z.1 + w.2 * z.2) =
                2 * cdNormSq u * (w.1 * z.1 + w.2 * z.2) := by ring0
  rw [hcoeff, cdSub_eq_add_neg, cdScale_sub_right1, cdSub_eq_add_neg, cdNeg_add, cdNeg_neg]
  congr 1
  rw [cdAdd_four_swap, cdAdd_comm (cdNeg (cdScale (w.1 * z.2) _)) (cdScale (w.2 * z.1) _),
      cdScale_sub_left1, cdScale_sub_left1, cdSub_eq_add_neg, cdSub_eq_add_neg,
      cdNeg_add, cdNeg_neg, cdAdd_comm (cdNeg (cdScale (w.1 * z.2) _)),
      cdAdd_comm (cdNeg (cdScale (w.2 * z.1) _)) (cdScale (w.1 * z.2) _)]

/-- **Exact Frame-Mismatch Least-Squares Identity (`(2r‖w‖²) ‖F_z X - F_w W‖² = ‖S W - Ŵ‖² + ω(w,z)² ‖HX‖²`):**
    Over ANY commutative ring `R`, trying a mismatched receiver angle `w` against paired readings
    from angle `z` decomposes orthogonally into refit error plus the irreducible floor
    `ω(w, z)² ‖H(X)‖²`. Over normalized reals (`r = 1, ‖w‖ = ‖z‖ = 1`),
    `min_W ‖F_θ X - F_φ W‖² = (1/2) sin²(θ - φ) ‖H(X)‖²`:
    - When `H(X) = 0` (pure `8D` shared overlap), every angle `φ` fits with `0` error.
    - When `H(X) ≠ 0` (horizon subspace), the minimum vanishes iff `φ ≡ θ (mod π)`. -/
theorem s15_mismatch_least_squares_exact {R : Type} [CommRing R] (u v : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (huv : cdDot u v = 0) (hEq : cdNormSq u = cdNormSq v)
    (z w : CD R 1) (X W : CD R 4) :
    let S : R := 2 * cdNormSq u * cdNormSq w
    let What : CD R 4 :=
      cdAdd (cdMul (cdConj (s15Embed u v w)) (cdMul (s15Embed u v z) X))
            (cdMul (cdConj (s15Embed u v (s1QuarterTurn w)))
                   (cdMul (s15Embed u v (s1QuarterTurn z)) X))
    let err1 := cdSub (cdMul (s15Embed u v z) X) (cdMul (s15Embed u v w) W)
    let err2 := cdSub (cdMul (s15Embed u v (s1QuarterTurn z)) X)
                      (cdMul (s15Embed u v (s1QuarterTurn w)) W)
    S * (cdNormSq err1 + cdNormSq err2) =
      cdNormSq (cdSub (cdScale S W) What) +
      (w.1 * z.2 - w.2 * z.1) * (w.1 * z.2 - w.2 * z.1) * cdNormSq (s15AssocOp u v X) := by
  obtain ⟨hXK, hKnorm⟩ := s15_HK_norm_pythag0 u v hu hv huv hEq X
  have hWhat := s15_pair_cross_op0 u v hu hv hEq z w X
  have hWhat_norm :
      cdNormSq (cdAdd (cdMul (cdConj (s15Embed u v w)) (cdMul (s15Embed u v z) X))
                      (cdMul (cdConj (s15Embed u v (s1QuarterTurn w)))
                             (cdMul (s15Embed u v (s1QuarterTurn z)) X))) =
        4 * cdNormSq u * cdNormSq u * cdNormSq w * cdNormSq z * cdNormSq X -
        (w.1 * z.2 - w.2 * z.1) * (w.1 * z.2 - w.2 * z.1) * cdNormSq (s15AssocOp u v X) := by
    rw [hWhat, cdNormSq_sub_polar0,
        ← cdDot_self (cdScale _ X), cdDot_scale_left1, cdDot_scale_right1, cdDot_self,
        cdDot_scale_left1, cdDot_scale_right1, hXK,
        ← cdDot_self (cdScale _ (s15SympOp u v X)), cdDot_scale_left1, cdDot_scale_right1,
        cdDot_self, hKnorm, cdNormSq_cd1 w, cdNormSq_cd1 z]
    ring0
  have hL4 := (cd_two_reference_consistent_all (R := R) (n := 4)).1
  have hConsZ := (s1_quarter_turn_conserves_s15 u v hu hv hEq z X).2
  have hConsW := (s1_quarter_turn_conserves_s15 u v hu hv hEq w W).2
  have hCross :
      cdDot (cdMul (s15Embed u v z) X) (cdMul (s15Embed u v w) W) +
      cdDot (cdMul (s15Embed u v (s1QuarterTurn z)) X)
            (cdMul (s15Embed u v (s1QuarterTurn w)) W) =
      cdDot W (cdAdd (cdMul (cdConj (s15Embed u v w)) (cdMul (s15Embed u v z) X))
                     (cdMul (cdConj (s15Embed u v (s1QuarterTurn w)))
                            (cdMul (s15Embed u v (s1QuarterTurn z)) X))) := by
    rw [cdDot_comm (cdMul (s15Embed u v z) X),
        cdDot_comm (cdMul (s15Embed u v (s1QuarterTurn z)) X),
        hL4 (s15Embed u v w) W (cdMul (s15Embed u v z) X),
        hL4 (s15Embed u v (s1QuarterTurn w)) W (cdMul (s15Embed u v (s1QuarterTurn z)) X),
        cdDot_add_right1]
  dsimp only
  rw [cdNormSq_sub_polar0, cdNormSq_sub_polar0, cdNormSq_sub_polar0,
      ← cdDot_self (cdScale _ W), cdDot_scale_left1, cdDot_scale_right1, cdDot_self,
      cdDot_scale_left1, hWhat_norm]
  have hLHS :
      (cdNormSq (cdMul (s15Embed u v z) X) -
        2 * cdDot (cdMul (s15Embed u v z) X) (cdMul (s15Embed u v w) W) +
        cdNormSq (cdMul (s15Embed u v w) W)) +
      (cdNormSq (cdMul (s15Embed u v (s1QuarterTurn z)) X) -
        2 * cdDot (cdMul (s15Embed u v (s1QuarterTurn z)) X)
                  (cdMul (s15Embed u v (s1QuarterTurn w)) W) +
        cdNormSq (cdMul (s15Embed u v (s1QuarterTurn w)) W)) =
      (cdNormSq (cdMul (s15Embed u v z) X) +
        cdNormSq (cdMul (s15Embed u v (s1QuarterTurn z)) X)) -
      2 * (cdDot (cdMul (s15Embed u v z) X) (cdMul (s15Embed u v w) W) +
           cdDot (cdMul (s15Embed u v (s1QuarterTurn z)) X)
                 (cdMul (s15Embed u v (s1QuarterTurn w)) W)) +
      (cdNormSq (cdMul (s15Embed u v w) W) +
        cdNormSq (cdMul (s15Embed u v (s1QuarterTurn w)) W)) := by ring0
  rw [hLHS, hConsZ, hConsW, hCross]
  ring0

/-- Element of the quaternion subalgebra `W = span(1, u, v, uv) ⊂ CD R 3`. -/
def quatSpanElem {R : Type} [CommRing R] (u v : CD R 3) (c0 c1 c2 c3 : R) : CD R 3 :=
  cdAdd (cdAdd (cdScale c0 cdOne) (cdScale c1 u))
        (cdAdd (cdScale c2 v) (cdScale c3 (cdMul u v)))

/-- Tilted `4D` plane `D_0(w) = (w + w*p, 0)` in `CD R 4` built from a basic `G₂` triple `(u, v, p)`. -/
def s15TiltPlane {R : Type} [CommRing R] (p w : CD R 3) : CD R 4 :=
  (cdAdd w (cdMul w p), cdZero)

private theorem cd3_dot_mul_right0 {R : Type} [CommRing R] (x y p : CD R 3) :
    cdDot (cdMul x p) (cdMul y p) = cdNormSq p * cdDot x y := by
  have hR := (cd_two_reference_consistent_all (R := R) (n := 3)).2.1
  rw [hR x p (cdMul y p), cd3_mul_conj_right p y, cdDot_scale_right1]

private theorem s15CycleOp_dot0 {R : Type} [CommRing R] (u v : CD R 3) (X Y : CD R 4) :
    cdDot (s15CycleOp u v X) (s15CycleOp u v Y) =
      (cdNormSq u * cdNormSq v) * cdDot X Y := by
  have hL4 := (cd_two_reference_consistent_all (R := R) (n := 4)).1
  have hU : ∀ A B : CD R 4, cdDot (s15OpU u A) (s15OpU u B) = cdNormSq u * cdDot A B := by
    intro A B
    dsimp only [s15OpU]
    rw [hL4 (u, cdZero) A (cdMul (u, cdZero) B)]
    have hc := (embedBlock_alternativity_cancel 1 (.flip false .base) u B).1
    change cdMul (cdConj (u, cdZero)) (cdMul (u, cdZero) B) = cdScale (cdNormSq u) B at hc
    rw [hc, cdDot_scale_right1]
  have hV : ∀ A B : CD R 4, cdDot (s15OpV v A) (s15OpV v B) = cdNormSq v * cdDot A B := by
    intro A B
    dsimp only [s15OpV]
    rw [hL4 (cdZero, v) A (cdMul (cdZero, v) B)]
    have hc := (embedBlock_alternativity_cancel 1 (.flip true .base) v B).1
    change cdMul (cdConj (cdZero, v)) (cdMul (cdZero, v) B) = cdScale (cdNormSq v) B at hc
    rw [hc, cdDot_scale_right1]
  dsimp only [s15CycleOp]
  rw [hU, hV]; ring0

/-- **Four Genuinely Perpendicular Cycling Real `S³` Planes (`D_0, M D_0, M² D_0, M³ D_0`):**
    Using a third unit axis `p ⊥ span(1, u, v, uv)` from the `G₂` basic triple `(u, v, p)`,
    the tilted `4D` subspace `D_0 = {(w + w*p, 0) : w ∈ W}` generates four mutually
    perpendicular `4D` subspaces spanning `16D` whose unit `S³` spheres cycle strictly
    `D_0 → D_1 → D_2 → D_3 → D_0` under `M = L_U L_V` (`M⁴ = (r₁ r₂)² I₁₆`). -/
theorem s15_four_cyclic_s3_planes {R : Type} [CommRing R] (u v p : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hp : cdRe p = 0)
    (huv : cdDot u v = 0) (hup : cdDot u p = 0) (hvp : cdDot v p = 0)
    (huvp : cdDot (cdMul u v) p = 0) (hp1 : cdNormSq p = 1)
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    let w := quatSpanElem u v a0 a1 a2 a3
    let w' := quatSpanElem u v b0 b1 b2 b3
    let d0 := s15TiltPlane p w
    let d1 := s15CycleOp u v d0
    let d2 := s15CycleOp u v d1
    let d3 := s15CycleOp u v d2
    let d0' := s15TiltPlane p w'
    let d1' := s15CycleOp u v d0'
    let d2' := s15CycleOp u v d1'
    let d3' := s15CycleOp u v d2'
    -- 1. Explicit `M²` flip and exact order-4 cyclic closure
    d2 = (cdScale (cdNormSq u * cdNormSq v) (cdAdd (cdNeg w) (cdMul w p)), cdZero) ∧
    s15CycleOp u v d3 = cdScale ((cdNormSq u * cdNormSq v) * (cdNormSq u * cdNormSq v)) d0 ∧
    -- 2. All 6 pairwise orthogonalities between the four `4D` (`S³`) planes
    (cdDot d0 d1' = 0 ∧ cdDot d0 d2' = 0 ∧ cdDot d0 d3' = 0 ∧
     cdDot d1 d2' = 0 ∧ cdDot d1 d3' = 0 ∧ cdDot d2 d3' = 0) ∧
    -- 3. Exact isometric norm scaling on all four `S³` spheres
    (cdNormSq d0 = 2 * cdNormSq w ∧
     cdNormSq d1 = 2 * (cdNormSq u * cdNormSq v) * cdNormSq w ∧
     cdNormSq d2 = 2 * ((cdNormSq u * cdNormSq v) * (cdNormSq u * cdNormSq v)) * cdNormSq w ∧
     cdNormSq d3 = 2 * ((cdNormSq u * cdNormSq v) * (cdNormSq u * cdNormSq v) *
                        (cdNormSq u * cdNormSq v)) * cdNormSq w) := by
  have hL3 := (cd_two_reference_consistent_all (R := R) (n := 3)).1
  have hcu : cdConj u = cdNeg u := cd_isImag_of_re_zero0 u hu
  have hcv : cdConj v = cdNeg v := cd_isImag_of_re_zero0 v hv
  have huv_re : cdRe (cdMul u v) = 0 := cd3_re_mul_imag_orth u v hu hv huv
  have hcuv : cdConj (cdMul u v) = cdNeg (cdMul u v) := cd_isImag_of_re_zero0 (cdMul u v) huv_re
  have hp_1 : cdDot p cdOne = 0 := by rw [cdDot_comm, cdDot_one_left0, hp]
  have hp_u : cdDot p u = 0 := by rw [cdDot_comm]; exact hup
  have hp_v : cdDot p v = 0 := by rw [cdDot_comm]; exact hvp
  have hp_uv : cdDot p (cdMul u v) = 0 := by rw [cdDot_comm]; exact huvp
  have hvu : cdMul v u = cdNeg (cdMul u v) := cd3_imag_anticomm v u hv hu (by rw [cdDot_comm]; exact huv)
  have hu_uv : cdMul u (cdMul u v) = cdNeg (cdScale (cdNormSq u) v) := by
    rw [cd3_left_alt, cd3_imag_sq u hu, cdMul_neg_left, cdMul_scale_left, cdMul_one_left]
  have huv_v : cdMul (cdMul u v) v = cdNeg (cdScale (cdNormSq v) u) := by
    rw [cd3_right_alt, cd3_imag_sq v hv, cdMul_neg_right, cdMul_scale_right, cdMul_one_right]
  have hv_uv : cdMul v (cdMul u v) = cdScale (cdNormSq v) u := by
    have h1 : cdMul v (cdMul u v) = cdNeg (cdMul v (cdMul v u)) := by rw [hvu, cdMul_neg_right, cdNeg_neg]
    rw [h1, cd3_left_alt, cd3_imag_sq v hv, cdMul_neg_left, cdMul_scale_left, cdMul_one_left, cdNeg_neg]
  have huv_u : cdMul (cdMul u v) u = cdScale (cdNormSq u) v := by
    have h1 : cdMul (cdMul u v) u = cdNeg (cdMul (cdMul v u) u) := by rw [hvu, cdMul_neg_left, cdNeg_neg]
    rw [h1, cd3_right_alt, cd3_imag_sq u hu, cdMul_neg_right, cdMul_scale_right, cdMul_one_right, cdNeg_neg]
  -- Every product `conj(b1) * b2` of basis elements `{1, u, v, uv}` is orthogonal to `p`.
  have h_orth_basis : ∀ (t : CD R 3),
      (t = cdOne ∨ t = u ∨ t = v ∨ t = cdMul u v) →
      ∀ c0 c1 c2 c3 : R, cdDot (cdMul (quatSpanElem u v c0 c1 c2 c3) p) t = 0 := by
    intro t ht c0 c1 c2 c3
    rw [hL3 (quatSpanElem u v c0 c1 c2 c3) p t]
    dsimp only [quatSpanElem]
    rw [cdConj_add, cdConj_add, cdConj_add,
        cdConj_scale, cdConj_scale, cdConj_scale, cdConj_scale,
        cdConj_one, hcu, hcv, hcuv,
        cdMul_add_left, cdMul_add_left, cdMul_add_left,
        cdMul_scale_left, cdMul_scale_left, cdMul_scale_left, cdMul_scale_left,
        cdMul_one_left, cdMul_neg_left, cdMul_neg_left, cdMul_neg_left,
        cdDot_add_right1, cdDot_add_right1, cdDot_add_right1,
        cdDot_scale_right1, cdDot_scale_right1, cdDot_scale_right1, cdDot_scale_right1,
        cdDot_neg_right, cdDot_neg_right, cdDot_neg_right]
    rcases ht with h | h | h | h <;> rw [h]
    · rw [cdMul_one_right, cdMul_one_right, cdMul_one_right, hp_1, hp_u, hp_v, hp_uv]; ring0
    · rw [cd3_imag_sq u hu, hvu, huv_u,
          cdDot_neg_right, cdDot_scale_right1, cdDot_neg_right, cdDot_scale_right1,
          hp_u, hp_1, hp_uv, hp_v]; ring0
    · rw [cd3_imag_sq v hv, huv_v,
          cdDot_neg_right, cdDot_scale_right1, cdDot_neg_right, cdDot_scale_right1,
          hp_v, hp_uv, hp_1, hp_u]; ring0
    · rw [hu_uv, hv_uv, cd3_imag_sq (cdMul u v) huv_re,
          cdDot_neg_right, cdDot_scale_right1, cdDot_scale_right1,
          cdDot_neg_right, cdDot_scale_right1,
          hp_uv, hp_v, hp_u, hp_1]; ring0
  -- Hence `w * p ⊥ W` for any `w, w' ∈ W`, and `octRefl u v (w * p) = +(r₁ r₂) • (w * p)`.
  have hwp_orth_W : ∀ c0 c1 c2 c3 e0 e1 e2 e3 : R,
      cdDot (cdMul (quatSpanElem u v c0 c1 c2 c3) p) (quatSpanElem u v e0 e1 e2 e3) = 0 := by
    intro c0 c1 c2 c3 e0 e1 e2 e3
    show cdDot (cdMul (quatSpanElem u v c0 c1 c2 c3) p)
               (cdAdd (cdAdd (cdScale e0 cdOne) (cdScale e1 u))
                      (cdAdd (cdScale e2 v) (cdScale e3 (cdMul u v)))) = 0
    rw [cdDot_add_right1, cdDot_add_right1, cdDot_add_right1,
        cdDot_scale_right1, cdDot_scale_right1, cdDot_scale_right1, cdDot_scale_right1,
        h_orth_basis cdOne (Or.inl rfl) c0 c1 c2 c3,
        h_orth_basis u (Or.inr (Or.inl rfl)) c0 c1 c2 c3,
        h_orth_basis v (Or.inr (Or.inr (Or.inl rfl))) c0 c1 c2 c3,
        h_orth_basis (cdMul u v) (Or.inr (Or.inr (Or.inr rfl))) c0 c1 c2 c3]
    ring0
  have hRefl_wp : ∀ c0 c1 c2 c3 : R,
      octRefl u v (cdMul (quatSpanElem u v c0 c1 c2 c3) p) =
        cdScale (cdNormSq u * cdNormSq v) (cdMul (quatSpanElem u v c0 c1 c2 c3) p) := by
    intro c0 c1 c2 c3
    rw [cd3_imag_reflection_formula u v _ hu hv huv,
        h_orth_basis cdOne (Or.inl rfl) c0 c1 c2 c3,
        h_orth_basis u (Or.inr (Or.inl rfl)) c0 c1 c2 c3,
        h_orth_basis v (Or.inr (Or.inr (Or.inl rfl))) c0 c1 c2 c3,
        h_orth_basis (cdMul u v) (Or.inr (Or.inr (Or.inr rfl))) c0 c1 c2 c3]
    have z1 : 2 * cdNormSq u * cdNormSq v * (0 : R) = 0 := by ring0
    have z2 : 2 * cdNormSq v * (0 : R) = 0 := by ring0
    have z3 : 2 * cdNormSq u * (0 : R) = 0 := by ring0
    have z4 : (2 : R) * 0 = 0 := by ring0
    rw [z1, z2, z3, z4, cdScale_zero, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_right, cdAdd_zero_right, cdSub_zero_right]
  have hRefl_W : ∀ c0 c1 c2 c3 : R,
      octRefl u v (quatSpanElem u v c0 c1 c2 c3) =
        cdNeg (cdScale (cdNormSq u * cdNormSq v) (quatSpanElem u v c0 c1 c2 c3)) :=
    fun c0 c1 c2 c3 => octRefl_on_quat_span0 u v hu hv huv c0 c1 c2 c3
  have hM_left_to_right : ∀ x : CD R 3, ∃ y : CD R 3, s15CycleOp u v (x, cdZero) = (cdZero, y) := by
    intro x
    refine ⟨cdMul (cdMul v (cdConj x)) u, ?_⟩
    dsimp only [s15CycleOp]
    rw [s15OpV_pair0, s15OpU_pair0, cdConj_zero, cdMul_zero_left, cdNeg_zero, cdMul_zero_right]
  have hd2_eq :
      s15CycleOp u v (s15CycleOp u v (s15TiltPlane p (quatSpanElem u v a0 a1 a2 a3))) =
        (cdScale (cdNormSq u * cdNormSq v)
          (cdAdd (cdNeg (quatSpanElem u v a0 a1 a2 a3))
                 (cdMul (quatSpanElem u v a0 a1 a2 a3) p)), cdZero) := by
    rw [(s15_cycle_op_order_four u v hu hv huv _).1]
    dsimp only [s15TiltPlane]
    apply Prod.ext
    · rw [octRefl_add0, hRefl_W a0 a1 a2 a3, hRefl_wp a0 a1 a2 a3,
          cdScale_add_right, cdScale_neg]
    · dsimp only [octRefl]
      rw [cdMul_zero_left, cdMul_zero_right, cdMul_zero_left, cdMul_zero_right, cdNeg_zero]
  have hd2'_eq :
      s15CycleOp u v (s15CycleOp u v (s15TiltPlane p (quatSpanElem u v b0 b1 b2 b3))) =
        (cdScale (cdNormSq u * cdNormSq v)
          (cdAdd (cdNeg (quatSpanElem u v b0 b1 b2 b3))
                 (cdMul (quatSpanElem u v b0 b1 b2 b3) p)), cdZero) := by
    rw [(s15_cycle_op_order_four u v hu hv huv _).1]
    dsimp only [s15TiltPlane]
    apply Prod.ext
    · rw [octRefl_add0, hRefl_W b0 b1 b2 b3, hRefl_wp b0 b1 b2 b3,
          cdScale_add_right, cdScale_neg]
    · dsimp only [octRefl]
      rw [cdMul_zero_left, cdMul_zero_right, cdMul_zero_left, cdMul_zero_right, cdNeg_zero]
  have h02 : cdDot (s15TiltPlane p (quatSpanElem u v a0 a1 a2 a3))
                   (s15CycleOp u v (s15CycleOp u v (s15TiltPlane p (quatSpanElem u v b0 b1 b2 b3)))) = 0 := by
    rw [hd2'_eq]
    dsimp only [s15TiltPlane]
    change cdDot (cdAdd (quatSpanElem u v a0 a1 a2 a3) (cdMul (quatSpanElem u v a0 a1 a2 a3) p))
                 (cdScale (cdNormSq u * cdNormSq v)
                   (cdAdd (cdNeg (quatSpanElem u v b0 b1 b2 b3))
                          (cdMul (quatSpanElem u v b0 b1 b2 b3) p))) +
           cdDot (cdZero : CD R 3) cdZero = 0
    have hz : cdDot (cdZero : CD R 3) cdZero = 0 := by rw [cdDot_self]; exact cdNormSq_zero
    rw [hz, cdDot_scale_right1, cdDot_add_left1, cdDot_add_right1, cdDot_add_right1,
        cdDot_neg_right, cdDot_neg_right,
        cdDot_comm (quatSpanElem u v a0 a1 a2 a3) (cdMul (quatSpanElem u v b0 b1 b2 b3) p),
        hwp_orth_W b0 b1 b2 b3 a0 a1 a2 a3,
        hwp_orth_W a0 a1 a2 a3 b0 b1 b2 b3,
        cd3_dot_mul_right0, hp1]
    ring0
  have h_lr_zero : ∀ x y : CD R 3, cdDot (R := R) (n := 4) (x, cdZero) (cdZero, y) = 0 := by
    intro x y
    change cdDot x cdZero + cdDot cdZero y = 0
    rw [cdDot_comm cdZero y]
    have hzx : cdDot x (cdZero : CD R 3) = 0 := by
      rw [← cdScale_zero (R := R) x, cdDot_scale_right1]; ring0
    have hzy : cdDot y (cdZero : CD R 3) = 0 := by
      rw [← cdScale_zero (R := R) y, cdDot_scale_right1]; ring0
    rw [hzx, hzy]; ring0
  have hnorm0 : cdNormSq (s15TiltPlane p (quatSpanElem u v a0 a1 a2 a3)) =
      2 * cdNormSq (quatSpanElem u v a0 a1 a2 a3) := by
    dsimp only [s15TiltPlane]
    change cdNormSq (cdAdd (quatSpanElem u v a0 a1 a2 a3) (cdMul (quatSpanElem u v a0 a1 a2 a3) p)) +
           cdNormSq (cdZero : CD R 3) = 2 * cdNormSq (quatSpanElem u v a0 a1 a2 a3)
    rw [cdNormSq_zero, cdNormSq_add_polar0, cdDot_comm (quatSpanElem u v a0 a1 a2 a3),
        hwp_orth_W a0 a1 a2 a3 a0 a1 a2 a3, ← cdDot_self (cdMul _ p), cd3_dot_mul_right0,
        hp1, cdDot_self]
    ring0
  dsimp only
  refine ⟨hd2_eq, (s15_cycle_op_order_four u v hu hv huv _).2.2, ⟨?_, h02, ?_, ?_, ?_, ?_⟩,
          ⟨hnorm0, ?_, ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := hM_left_to_right (cdAdd (quatSpanElem u v b0 b1 b2 b3)
                                              (cdMul (quatSpanElem u v b0 b1 b2 b3) p))
    change cdDot (s15TiltPlane p (quatSpanElem u v a0 a1 a2 a3))
                 (s15CycleOp u v (cdAdd (quatSpanElem u v b0 b1 b2 b3)
                                        (cdMul (quatSpanElem u v b0 b1 b2 b3) p), cdZero)) = 0
    rw [hy]; exact h_lr_zero _ y
  · rw [hd2'_eq]
    obtain ⟨y, hy⟩ := hM_left_to_right _
    rw [hy]; exact h_lr_zero _ y
  · rw [hd2'_eq, cdDot_comm]
    obtain ⟨y, hy⟩ := hM_left_to_right (cdAdd (quatSpanElem u v a0 a1 a2 a3)
                                              (cdMul (quatSpanElem u v a0 a1 a2 a3) p))
    change cdDot _ (s15CycleOp u v (cdAdd (quatSpanElem u v a0 a1 a2 a3)
                                          (cdMul (quatSpanElem u v a0 a1 a2 a3) p), cdZero)) = 0
    rw [hy]; exact h_lr_zero _ y
  · rw [s15CycleOp_dot0, h02]; ring0
  · rw [hd2_eq, hd2'_eq]
    obtain ⟨y, hy⟩ := hM_left_to_right _
    rw [hy]; exact h_lr_zero _ y
  · rw [← cdDot_self, s15CycleOp_dot0, cdDot_self, hnorm0]; ring0
  · rw [← cdDot_self, s15CycleOp_dot0, s15CycleOp_dot0, cdDot_self, hnorm0]; ring0
  · rw [← cdDot_self, s15CycleOp_dot0, s15CycleOp_dot0, s15CycleOp_dot0, cdDot_self, hnorm0]; ring0

end IdentityGenerator.G2AndProjections
