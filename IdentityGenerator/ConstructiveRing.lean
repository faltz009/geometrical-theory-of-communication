import Lean

/-!
# Zero-Axiom Constructive Commutative Ring Reflection (`ring0`)

Proves arbitrary polynomial equalities over any `[Lean.Grind.CommRing R]` (including `Int`)
using **zero Lean axioms** — not `propext`, not `Classical.choice`, not `Quot.sound`.

Every soundness lemma is proved strictly from the `Lean.Grind.CommRing` structure fields
and kernel definitional reduction (`rfl`). The `ring0` tactic is purely a compile-time
proof-term elaborator that produces an axiom-free application of `ring0_eq ... rfl`.
-/

namespace IdentityGenerator.ConstructiveRing

open Lean.Grind

/-! ## 1. Basic Zero-Axiom Ring Identities -/

theorem r_zero_add {R : Type} [CommRing R] (a : R) : 0 + a = a := by
  rw [Semiring.add_comm, Semiring.add_zero]

theorem r_add_neg_cancel {R : Type} [CommRing R] (a : R) : a + -a = 0 := by
  rw [Semiring.add_comm, Ring.neg_add_cancel]

theorem r_neg_unique {R : Type} [CommRing R] {a b : R} (h : a + b = 0) : b = -a := by
  have h1 : -a + (a + b) = -a + 0 := congrArg (-a + ·) h
  rw [← Semiring.add_assoc, Ring.neg_add_cancel, r_zero_add, Semiring.add_zero] at h1
  exact h1

theorem r_neg_zero {R : Type} [CommRing R] : -(0 : R) = 0 :=
  (r_neg_unique (Semiring.add_zero (0 : R))).symm

theorem r_neg_neg {R : Type} [CommRing R] (a : R) : -(-a) = a :=
  (r_neg_unique (Ring.neg_add_cancel a)).symm

theorem r_neg_add {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  apply (r_neg_unique _).symm
  rw [Semiring.add_assoc, ← Semiring.add_assoc b (-a) (-b), Semiring.add_comm b (-a),
      Semiring.add_assoc (-a) b (-b), r_add_neg_cancel, Semiring.add_zero, r_add_neg_cancel]

theorem r_neg_mul {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  apply r_neg_unique
  rw [← Semiring.right_distrib, r_add_neg_cancel, Semiring.zero_mul]

theorem r_mul_neg {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [CommSemiring.mul_comm, r_neg_mul, CommSemiring.mul_comm]

theorem r_neg_mul_neg {R : Type} [CommRing R] (a b : R) : (-a) * (-b) = a * b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

theorem r_sub_eq_zero_iff {R : Type} [CommRing R] {a b : R} : a - b = 0 → a = b := by
  intro h
  rw [Ring.sub_eq_add_neg] at h
  have h1 : (a + -b) + b = 0 + b := congrArg (· + b) h
  rw [Semiring.add_assoc, Ring.neg_add_cancel, Semiring.add_zero, r_zero_add] at h1
  exact h1

theorem r_add_cancel_right {R : Type} [CommRing R] {a b c : R} (h : a + c = b + c) : a = b := by
  have h1 : (a + c) + -c = (b + c) + -c := congrArg (· + -c) h
  rw [Semiring.add_assoc, Semiring.add_assoc, r_add_neg_cancel, Semiring.add_zero, Semiring.add_zero] at h1
  exact h1

/-! ## 2. Zero-Axiom Integer Embedding `castInt : Int → R` -/

def castNat {R : Type} [CommRing R] : Nat → R
  | 0     => 0
  | n + 1 => castNat n + 1

theorem castNat_eq_ofNat {R : Type} [CommRing R] : (n : Nat) → castNat n = (OfNat.ofNat n : R)
  | 0     => rfl
  | n + 1 => by
      change castNat n + 1 = OfNat.ofNat (n + 1)
      rw [castNat_eq_ofNat n, ← Semiring.ofNat_succ]

theorem castNat_add {R : Type} [CommRing R] (a : Nat) : (b : Nat) →
    castNat (a + b) = (castNat a : R) + castNat b
  | 0     => by change castNat a = castNat a + 0; rw [Semiring.add_zero]
  | b + 1 => by
      change castNat (a + b) + 1 = castNat a + (castNat b + 1)
      rw [castNat_add a b, Semiring.add_assoc]

theorem castNat_mul {R : Type} [CommRing R] (a : Nat) : (b : Nat) →
    castNat (a * b) = (castNat a : R) * castNat b
  | 0     => by change (0 : R) = castNat a * 0; rw [Semiring.mul_zero]
  | b + 1 => by
      change castNat (a * b + a) = castNat a * (castNat b + 1)
      rw [castNat_add, castNat_mul a b, Semiring.left_distrib, Semiring.mul_one]

def castInt {R : Type} [CommRing R] : Int → R
  | Int.ofNat n   => castNat n
  | Int.negSucc n => -(castNat (n + 1))

theorem castInt_ofNat_eq {R : Type} [CommRing R] (n : Nat) :
    castInt (Int.ofNat n) = (OfNat.ofNat n : R) :=
  castNat_eq_ofNat n

theorem castInt_neg {R : Type} [CommRing R] : (z : Int) → castInt (-z) = -(castInt z : R)
  | Int.ofNat 0       => r_neg_zero.symm
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc n     => (r_neg_neg (castNat (n + 1))).symm

private theorem castNat_sub_aux {R : Type} [CommRing R] : (a b : Nat) →
    castInt (Int.subNatNat a b) = (castNat a : R) + -(castNat b)
  | a, 0 => by
      have hs : Int.subNatNat a 0 = Int.ofNat a := by
        unfold Int.subNatNat; rw [Nat.zero_sub, Nat.sub_zero]
      rw [hs]
      change castNat a = castNat a + -(0 : R)
      rw [r_neg_zero, Semiring.add_zero]
  | 0, b + 1 => by
      change -(castNat (b + 1)) = (0 : R) + -(castNat (b + 1))
      rw [r_zero_add]
  | a + 1, b + 1 => by
      have hsub : Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
        unfold Int.subNatNat
        have h1 : (b + 1) - (a + 1) = b - a := Nat.succ_sub_succ b a
        rw [h1]
        cases h : b - a with
        | zero =>
            have h2 : (a + 1) - (b + 1) = a - b := Nat.succ_sub_succ a b
            rw [h2]
        | succ k => rfl
      rw [hsub, castNat_sub_aux a b]
      change castNat a + -castNat b = (castNat a + 1) + -(castNat b + 1)
      rw [r_neg_add, Semiring.add_assoc (castNat a) 1 (-castNat b + -1),
          ← Semiring.add_assoc 1 (-castNat b) (-1), Semiring.add_comm 1 (-castNat b),
          Semiring.add_assoc (-castNat b) 1 (-1), r_add_neg_cancel, Semiring.add_zero]

theorem castInt_add {R : Type} [CommRing R] : (a b : Int) →
    castInt (a + b) = (castInt a : R) + castInt b
  | Int.ofNat m, Int.ofNat n => castNat_add m n
  | Int.ofNat m, Int.negSucc n => castNat_sub_aux m (n + 1)
  | Int.negSucc m, Int.ofNat n => by
      change castInt (Int.subNatNat n (m + 1)) = -(castNat (m + 1)) + castNat n
      rw [castNat_sub_aux n (m + 1), Semiring.add_comm]
  | Int.negSucc m, Int.negSucc n => by
      change -(castNat (m + n + 2)) = -(castNat (m + 1)) + -(castNat (n + 1))
      have h : m + n + 2 = (m + 1) + (n + 1) := by
        rw [Nat.add_assoc m 1 (n + 1), Nat.add_comm 1 (n + 1), ← Nat.add_assoc m (n + 1) 1,
            ← Nat.add_assoc m n 1, Nat.add_assoc (m + n) 1 1]
      rw [h, castNat_add, r_neg_add]

theorem castInt_mul {R : Type} [CommRing R] : (a b : Int) →
    castInt (a * b) = (castInt a : R) * castInt b
  | Int.ofNat m, Int.ofNat n => castNat_mul m n
  | Int.ofNat m, Int.negSucc n => by
      change castInt (Int.negOfNat (m * (n + 1))) = castNat m * -(castNat (n + 1))
      cases h : m * (n + 1) with
      | zero =>
          change (0 : R) = castNat m * -(castNat (n + 1))
          rw [r_mul_neg, ← castNat_mul, h]
          exact r_neg_zero.symm
      | succ k =>
          change -(castNat (k + 1)) = castNat m * -(castNat (n + 1))
          rw [r_mul_neg, ← castNat_mul, h]
  | Int.negSucc m, Int.ofNat n => by
      change castInt (Int.negOfNat ((m + 1) * n)) = -(castNat (m + 1)) * castNat n
      cases h : (m + 1) * n with
      | zero =>
          change (0 : R) = -(castNat (m + 1)) * castNat n
          rw [r_neg_mul, ← castNat_mul, h]
          exact r_neg_zero.symm
      | succ k =>
          change -(castNat (k + 1)) = -(castNat (m + 1)) * castNat n
          rw [r_neg_mul, ← castNat_mul, h]
  | Int.negSucc m, Int.negSucc n => by
      change castNat ((m + 1) * (n + 1)) = -(castNat (m + 1)) * -(castNat (n + 1))
      rw [r_neg_mul_neg, castNat_mul]

/-! ## 3. Canonical Sorted Sparse Polynomials (`Mon`, `Poly`, `RExpr`) -/

abbrev Mon := List Nat
abbrev Poly := List (Int × Mon)

def natCmp : Nat → Nat → Ordering
  | 0, 0         => .eq
  | 0, _ + 1     => .lt
  | _ + 1, 0     => .gt
  | a + 1, b + 1 => natCmp a b

theorem natCmp_eq : (a b : Nat) → natCmp a b = .eq → a = b
  | 0, 0, _         => rfl
  | 0, _ + 1, h     => nomatch h
  | _ + 1, 0, h     => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (natCmp_eq a b h)

def monCmp : Mon → Mon → Ordering
  | [], []           => .eq
  | [], _ :: _       => .lt
  | _ :: _, []       => .gt
  | a :: as, b :: bs =>
      match natCmp a b with
      | .lt => .lt
      | .eq => monCmp as bs
      | .gt => .gt

theorem monCmp_eq : (m1 m2 : Mon) → monCmp m1 m2 = .eq → m1 = m2
  | [], [], _         => rfl
  | [], _ :: _, h     => nomatch h
  | _ :: _, [], h     => nomatch h
  | a :: as, b :: bs, h => by
      change (match natCmp a b with | Ordering.lt => Ordering.lt | Ordering.eq => monCmp as bs | Ordering.gt => Ordering.gt) = Ordering.eq at h
      cases hcmp : natCmp a b with
      | lt => rw [hcmp] at h; exact nomatch h
      | gt => rw [hcmp] at h; exact nomatch h
      | eq =>
          rw [hcmp] at h
          rw [natCmp_eq a b hcmp, monCmp_eq as bs h]

def monInsert (a : Nat) : Mon → Mon
  | []      => [a]
  | b :: bs =>
      match natCmp a b with
      | .lt => a :: b :: bs
      | .eq => a :: b :: bs
      | .gt => b :: monInsert a bs

def monMul : Mon → Mon → Mon
  | [], m2      => m2
  | a :: as, m2 => monInsert a (monMul as m2)

def evalMon {R : Type} [CommRing R] (env : Nat → R) : Mon → R
  | []      => 1
  | i :: is => env i * evalMon env is

theorem evalMon_insert {R : Type} [CommRing R] (env : Nat → R) (a : Nat) : (m : Mon) →
    evalMon env (monInsert a m) = env a * evalMon env m
  | [] => rfl
  | b :: bs => by
      change evalMon env (match natCmp a b with
        | .lt => a :: b :: bs
        | .eq => a :: b :: bs
        | .gt => b :: monInsert a bs) = env a * evalMon env (b :: bs)
      cases natCmp a b with
      | lt => rfl
      | eq => rfl
      | gt =>
          change env b * evalMon env (monInsert a bs) = env a * (env b * evalMon env bs)
          rw [evalMon_insert env a bs, ← Semiring.mul_assoc,
              CommSemiring.mul_comm (env b) (env a), Semiring.mul_assoc]

theorem evalMon_mul {R : Type} [CommRing R] (env : Nat → R) : (m1 m2 : Mon) →
    evalMon env (monMul m1 m2) = evalMon env m1 * evalMon env m2
  | [], m2 => by
      change evalMon env m2 = 1 * evalMon env m2
      rw [Semiring.one_mul]
  | a :: as, m2 => by
      change evalMon env (monInsert a (monMul as m2)) = (env a * evalMon env as) * evalMon env m2
      rw [evalMon_insert, evalMon_mul env as m2, Semiring.mul_assoc]

def evalPoly {R : Type} [CommRing R] (env : Nat → R) : Poly → R
  | []            => 0
  | (c, m) :: rest => castInt c * evalMon env m + evalPoly env rest

def intIsZero : Int → Bool
  | Int.ofNat 0       => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _     => false

theorem castInt_of_intIsZero {R : Type} [CommRing R] : (z : Int) → intIsZero z = true → (castInt z : R) = 0
  | Int.ofNat 0, _     => rfl
  | Int.ofNat (_+1), h => nomatch h
  | Int.negSucc _, h   => nomatch h

def polyInsert (c1 : Int) (m1 : Mon) : Poly → Poly
  | [] =>
      match intIsZero c1 with
      | true  => []
      | false => [(c1, m1)]
  | (c2, m2) :: r2 =>
      match monCmp m1 m2 with
      | .lt =>
          match intIsZero c1 with
          | true  => (c2, m2) :: r2
          | false => (c1, m1) :: (c2, m2) :: r2
      | .gt => (c2, m2) :: polyInsert c1 m1 r2
      | .eq =>
          match intIsZero (c1 + c2) with
          | true  => r2
          | false => (c1 + c2, m1) :: r2

def polyAdd : Poly → Poly → Poly
  | [], p2            => p2
  | (c1, m1) :: r1, p2 => polyInsert c1 m1 (polyAdd r1 p2)

theorem evalPoly_insert {R : Type} [CommRing R] (env : Nat → R) (c1 : Int) (m1 : Mon) : (p2 : Poly) →
    evalPoly env (polyInsert c1 m1 p2) = castInt c1 * evalMon env m1 + evalPoly env p2
  | [] => by
      change evalPoly env (match intIsZero c1 with | true => [] | false => [(c1, m1)]) =
        castInt c1 * evalMon env m1 + 0
      cases hz : intIsZero c1 with
      | true =>
          change (0 : R) = castInt c1 * evalMon env m1 + 0
          rw [castInt_of_intIsZero c1 hz, Semiring.zero_mul, Semiring.add_zero]
      | false => rfl
  | (c2, m2) :: r2 => by
      change evalPoly env (match monCmp m1 m2 with
        | .lt => match intIsZero c1 with
                 | true  => (c2, m2) :: r2
                 | false => (c1, m1) :: (c2, m2) :: r2
        | .gt => (c2, m2) :: polyInsert c1 m1 r2
        | .eq => match intIsZero (c1 + c2) with
                 | true  => r2
                 | false => (c1 + c2, m1) :: r2) =
        castInt c1 * evalMon env m1 + evalPoly env ((c2, m2) :: r2)
      cases hcmp : monCmp m1 m2 with
      | lt =>
          cases hz : intIsZero c1 with
          | true =>
              change evalPoly env ((c2, m2) :: r2) = castInt c1 * evalMon env m1 + evalPoly env ((c2, m2) :: r2)
              rw [castInt_of_intIsZero c1 hz, Semiring.zero_mul, r_zero_add]
          | false => rfl
      | gt =>
          change castInt c2 * evalMon env m2 + evalPoly env (polyInsert c1 m1 r2) =
            castInt c1 * evalMon env m1 + (castInt c2 * evalMon env m2 + evalPoly env r2)
          rw [evalPoly_insert env c1 m1 r2, ← Semiring.add_assoc,
              Semiring.add_comm (castInt c2 * evalMon env m2) (castInt c1 * evalMon env m1),
              Semiring.add_assoc]
      | eq =>
          have hm : m1 = m2 := monCmp_eq m1 m2 hcmp
          subst hm
          cases hz : intIsZero (c1 + c2) with
          | true =>
              change evalPoly env r2 = castInt c1 * evalMon env m1 + (castInt c2 * evalMon env m1 + evalPoly env r2)
              have hc0 : (castInt c1 : R) + castInt c2 = 0 := by
                rw [← castInt_add]; exact castInt_of_intIsZero (c1 + c2) hz
              rw [← Semiring.add_assoc, ← Semiring.right_distrib, hc0, Semiring.zero_mul, r_zero_add]
          | false =>
              change castInt (c1 + c2) * evalMon env m1 + evalPoly env r2 =
                castInt c1 * evalMon env m1 + (castInt c2 * evalMon env m1 + evalPoly env r2)
              rw [castInt_add, Semiring.right_distrib, Semiring.add_assoc]

theorem evalPoly_add {R : Type} [CommRing R] (env : Nat → R) : (p1 p2 : Poly) →
    evalPoly env (polyAdd p1 p2) = evalPoly env p1 + evalPoly env p2
  | [], p2 => by
      change evalPoly env p2 = 0 + evalPoly env p2
      rw [r_zero_add]
  | (c1, m1) :: r1, p2 => by
      change evalPoly env (polyInsert c1 m1 (polyAdd r1 p2)) =
        (castInt c1 * evalMon env m1 + evalPoly env r1) + evalPoly env p2
      rw [evalPoly_insert, evalPoly_add env r1 p2, Semiring.add_assoc]

def polyNeg : Poly → Poly
  | []             => []
  | (c, m) :: rest => (-c, m) :: polyNeg rest

theorem evalPoly_neg {R : Type} [CommRing R] (env : Nat → R) : (p : Poly) →
    evalPoly env (polyNeg p) = -(evalPoly env p)
  | [] => r_neg_zero.symm
  | (c, m) :: rest => by
      change castInt (-c) * evalMon env m + evalPoly env (polyNeg rest) =
        -(castInt c * evalMon env m + evalPoly env rest)
      rw [castInt_neg, r_neg_mul, evalPoly_neg env rest, r_neg_add]

def polyScaleTerm (c : Int) (m : Mon) : Poly → Poly
  | []              => []
  | (c', m') :: rest =>
      match intIsZero (c * c') with
      | true  => polyScaleTerm c m rest
      | false => polyAdd [(c * c', monMul m m')] (polyScaleTerm c m rest)

theorem evalPoly_scaleTerm {R : Type} [CommRing R] (env : Nat → R) (c : Int) (m : Mon) :
    (p : Poly) → evalPoly env (polyScaleTerm c m p) = (castInt c * evalMon env m) * evalPoly env p
  | [] => by
      change (0 : R) = (castInt c * evalMon env m) * 0
      rw [Semiring.mul_zero]
  | (c', m') :: rest => by
      change evalPoly env (match intIsZero (c * c') with
        | true  => polyScaleTerm c m rest
        | false => polyAdd [(c * c', monMul m m')] (polyScaleTerm c m rest)) =
        (castInt c * evalMon env m) * (castInt c' * evalMon env m' + evalPoly env rest)
      cases hz : intIsZero (c * c') with
      | true =>
          change evalPoly env (polyScaleTerm c m rest) =
            (castInt c * evalMon env m) * (castInt c' * evalMon env m' + evalPoly env rest)
          rw [evalPoly_scaleTerm env c m rest, Semiring.left_distrib]
          have h0 : (castInt c * evalMon env m) * (castInt c' * evalMon env m') = 0 := by
            have hrearr :
                (castInt c * evalMon env m) * (castInt c' * evalMon env m') =
                (castInt (c * c')) * (evalMon env m * evalMon env m') := by
              rw [castInt_mul, Semiring.mul_assoc,
                  ← Semiring.mul_assoc (evalMon env m) (castInt c'),
                  CommSemiring.mul_comm (evalMon env m) (castInt c'),
                  Semiring.mul_assoc (castInt c'), ← Semiring.mul_assoc]
            rw [hrearr, castInt_of_intIsZero (c * c') hz, Semiring.zero_mul]
          rw [h0, r_zero_add]
      | false =>
          change evalPoly env (polyAdd [(c * c', monMul m m')] (polyScaleTerm c m rest)) =
            (castInt c * evalMon env m) * (castInt c' * evalMon env m' + evalPoly env rest)
          rw [evalPoly_add, evalPoly_scaleTerm env c m rest]
          change (castInt (c * c') * evalMon env (monMul m m') + 0) +
            (castInt c * evalMon env m) * evalPoly env rest =
            (castInt c * evalMon env m) * (castInt c' * evalMon env m' + evalPoly env rest)
          rw [Semiring.add_zero, castInt_mul, evalMon_mul, Semiring.left_distrib,
              Semiring.mul_assoc, ← Semiring.mul_assoc (castInt c') (evalMon env m),
              CommSemiring.mul_comm (castInt c') (evalMon env m),
              Semiring.mul_assoc (evalMon env m), ← Semiring.mul_assoc]

def polyMul : Poly → Poly → Poly
  | [], _              => []
  | (c, m) :: rest, p2 => polyAdd (polyScaleTerm c m p2) (polyMul rest p2)

theorem evalPoly_mul {R : Type} [CommRing R] (env : Nat → R) : (p1 p2 : Poly) →
    evalPoly env (polyMul p1 p2) = evalPoly env p1 * evalPoly env p2
  | [], p2 => by
      change (0 : R) = 0 * evalPoly env p2
      rw [Semiring.zero_mul]
  | (c, m) :: rest, p2 => by
      change evalPoly env (polyAdd (polyScaleTerm c m p2) (polyMul rest p2)) =
        (castInt c * evalMon env m + evalPoly env rest) * evalPoly env p2
      rw [evalPoly_add, evalPoly_scaleTerm, evalPoly_mul env rest p2, Semiring.right_distrib]

inductive RExpr where
  | zero
  | one
  | nat (n : Nat)
  | var (i : Nat)
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | neg (a : RExpr)
  | mul (a b : RExpr)

def evalExpr {R : Type} [CommRing R] (env : Nat → R) : RExpr → R
  | .zero    => 0
  | .one     => 1
  | .nat n   => OfNat.ofNat n
  | .var i   => env i
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .neg a   => -(evalExpr env a)
  | .mul a b => evalExpr env a * evalExpr env b

def normExpr : RExpr → Poly
  | .zero        => []
  | .one         => [(1, [])]
  | .nat 0       => []
  | .nat (n + 1) => [(Int.ofNat (n + 1), [])]
  | .var i       => [(1, [i])]
  | .add a b     => polyAdd (normExpr a) (normExpr b)
  | .sub a b     => polyAdd (normExpr a) (polyNeg (normExpr b))
  | .neg a       => polyNeg (normExpr a)
  | .mul a b     => polyMul (normExpr a) (normExpr b)

theorem evalPoly_norm {R : Type} [CommRing R] (env : Nat → R) : (e : RExpr) →
    evalPoly env (normExpr e) = evalExpr env e
  | .zero => rfl
  | .one  => by
      change (0 + 1 : R) * 1 + 0 = 1
      rw [r_zero_add, Semiring.mul_one, Semiring.add_zero]
  | .nat 0 => rfl
  | .nat (n + 1) => by
      change castInt (Int.ofNat (n + 1)) * 1 + 0 = OfNat.ofNat (n + 1)
      rw [castInt_ofNat_eq, Semiring.mul_one, Semiring.add_zero]
  | .var i => by
      change (0 + 1 : R) * (env i * 1) + 0 = env i
      rw [r_zero_add, Semiring.mul_one, Semiring.one_mul, Semiring.add_zero]
  | .add a b => by
      change evalPoly env (polyAdd (normExpr a) (normExpr b)) = evalExpr env a + evalExpr env b
      rw [evalPoly_add, evalPoly_norm env a, evalPoly_norm env b]
  | .sub a b => by
      change evalPoly env (polyAdd (normExpr a) (polyNeg (normExpr b))) = evalExpr env a - evalExpr env b
      rw [evalPoly_add, evalPoly_neg, evalPoly_norm env a, evalPoly_norm env b, Ring.sub_eq_add_neg]
  | .neg a => by
      change evalPoly env (polyNeg (normExpr a)) = -(evalExpr env a)
      rw [evalPoly_neg, evalPoly_norm env a]
  | .mul a b => by
      change evalPoly env (polyMul (normExpr a) (normExpr b)) = evalExpr env a * evalExpr env b
      rw [evalPoly_mul, evalPoly_norm env a, evalPoly_norm env b]

/-- **Master Zero-Axiom Ring Reflection Theorem (`depends on axioms: []`):** -/
theorem ring0_eq {R : Type} [CommRing R] (env : Nat → R) (e1 e2 : RExpr)
    (h : normExpr e1 = normExpr e2) : evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_norm env e1, ← evalPoly_norm env e2, h]

def envGet {R : Type} [CommRing R] : List R → Nat → R
  | [], _          => 0
  | x :: _, 0      => x
  | _ :: xs, n + 1 => envGet xs n

/-! ## 4. Constructive Zero-Axiom `ring0` Tactic (Elaborator Only) -/

open Lean Meta Elab Tactic

private def findOrAddAtom (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Nat := do
  let arr ← atoms.get
  for i in [:arr.size] do
    if ← isDefEq arr[i]! e then
      return i
  let idx := arr.size
  atoms.set (arr.push e)
  return idx

private partial def reflectRExpr (ty : Expr) (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Expr := do
  let e ← whnfR e
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b =>
      let ra ← reflectRExpr ty atoms a
      let rb ← reflectRExpr ty atoms b
      return mkApp2 (mkConst ``RExpr.add) ra rb
  | HSub.hSub _ _ _ _ a b =>
      let ra ← reflectRExpr ty atoms a
      let rb ← reflectRExpr ty atoms b
      return mkApp2 (mkConst ``RExpr.sub) ra rb
  | HMul.hMul _ _ _ _ a b =>
      let ra ← reflectRExpr ty atoms a
      let rb ← reflectRExpr ty atoms b
      return mkApp2 (mkConst ``RExpr.mul) ra rb
  | Neg.neg _ _ a =>
      let ra ← reflectRExpr ty atoms a
      return mkApp (mkConst ``RExpr.neg) ra
  | OfNat.ofNat _ n _ =>
      match n.rawNatLit? with
      | some 0 => return mkConst ``RExpr.zero
      | some 1 => return mkConst ``RExpr.one
      | some k => return mkApp (mkConst ``RExpr.nat) (mkNatLit k)
      | none   =>
          let idx ← findOrAddAtom atoms e
          return mkApp (mkConst ``RExpr.var) (mkNatLit idx)
  | _ =>
      let idx ← findOrAddAtom atoms e
      return mkApp (mkConst ``RExpr.var) (mkNatLit idx)

private def buildEnv (ty : Expr) (inst : Expr) (atoms : Array Expr) : MetaM Expr := do
  let mut listE := mkApp (mkConst ``List.nil [Level.zero]) ty
  for a in atoms.reverse do
    listE := mkApp3 (mkConst ``List.cons [Level.zero]) ty a listE
  return mkApp3 (mkConst ``envGet) ty inst listE

elab "ring0" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let tgt ← whnfR (← goal.getType)
    let some (ty, lhs, rhs) := tgt.eq?
      | throwError "ring0: goal is not an equality"
    let inst ← synthInstance (mkApp (mkConst ``Lean.Grind.CommRing [Level.zero]) ty)
    let atomsRef ← IO.mkRef (#[] : Array Expr)
    let e1 ← reflectRExpr ty atomsRef lhs
    let e2 ← reflectRExpr ty atomsRef rhs
    let atoms ← atomsRef.get
    let env ← buildEnv ty inst atoms
    let norm1 := mkApp (mkConst ``normExpr) e1
    -- Fail inside the tactic so alternatives can run before kernel checking.
    let norm2 := mkApp (mkConst ``normExpr) e2
    unless ← isDefEq norm1 norm2 do
      throwError "ring0: normalized forms do not match"
    let rflPrf ← mkEqRefl norm1
    let prf := mkApp6 (mkConst ``ring0_eq) ty inst env e1 e2 rflPrf
    if !(← isDefEq (← inferType prf) tgt) then
      throwError "ring0: reflected expression does not match the goal"
    goal.assign prf

/-! ## 5. Zero-Axiom Constructive `Nat`, `Int`, and `List` Helpers -/

theorem nat_not_le_of_lt {a b : Nat} (h : a < b) : ¬ b ≤ a :=
  fun hle => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h hle)

theorem nat_le_of_not_lt : (a b : Nat) → ¬ a < b → b ≤ a
  | _, 0, _         => Nat.zero_le _
  | 0, _ + 1, h     => False.elim (h (Nat.zero_lt_succ _))
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_le_of_not_lt a b (fun hlt => h (Nat.succ_lt_succ hlt)))

theorem nat_lt_or_ge : (a b : Nat) → a < b ∨ b ≤ a
  | _, 0         => Or.inr (Nat.zero_le _)
  | 0, _ + 1     => Or.inl (Nat.zero_lt_succ _)
  | a + 1, b + 1 =>
      match nat_lt_or_ge a b with
      | Or.inl h => Or.inl (Nat.succ_lt_succ h)
      | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem nat_add_sub_cancel (a : Nat) : (b : Nat) → (a + b) - b = a
  | 0     => rfl
  | b + 1 => by
      change (a + b + 1) - (b + 1) = a
      rw [Nat.succ_sub_succ, nat_add_sub_cancel a b]

theorem nat_sub_add_cancel : {a b : Nat} → b ≤ a → (a - b) + b = a
  | a, 0, _         => rfl
  | 0, _ + 1, h     => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
      have h' : b ≤ a := Nat.le_of_succ_le_succ h
      change ((a + 1) - (b + 1) + b) + 1 = a + 1
      rw [Nat.succ_sub_succ, nat_sub_add_cancel h']

theorem nat_sub_lt_of_pos_le {a b : Nat} (hb : 0 < b) (hle : b ≤ a) : a - b < a := by
  have hcancel := nat_sub_add_cancel hle
  have hlt : a - b + 0 < a - b + b := Nat.add_lt_add_left hb (a - b)
  rw [hcancel] at hlt
  exact hlt

theorem nat_add_cancel_right {a b c : Nat} : a + c = b + c → a = b := by
  intro h
  have h1 := congrArg (· - c) h
  rw [nat_add_sub_cancel, nat_add_sub_cancel] at h1
  exact h1

theorem nat_mul_right_distrib (a b : Nat) : (c : Nat) → (a + b) * c = a * c + b * c
  | 0     => rfl
  | c + 1 => by
      change (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
      rw [nat_mul_right_distrib a b c, Nat.add_assoc (a * c) a (b * c + b),
          ← Nat.add_assoc a (b * c) b, Nat.add_comm a (b * c),
          Nat.add_assoc (b * c) a b, ← Nat.add_assoc (a * c) (b * c) (a + b)]

theorem nat_mul_assoc (a b : Nat) : (c : Nat) → (a * b) * c = a * (b * c)
  | 0     => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nat_mul_assoc a b c, Nat.left_distrib]

theorem nat_eq_of_add_eq_zero {a b : Nat} : a + b = 0 → a = 0 ∧ b = 0 := by
  cases b with
  | zero => intro h; exact ⟨h, rfl⟩
  | succ k => intro h; exact nomatch h

theorem dite_pos0 {p : Prop} [Decidable p] {α : Sort u} {t : p → α} {e : ¬ p → α}
    (h : p) : (if hp : p then t hp else e hp) = t h := by
  unfold dite
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem dite_neg0 {p : Prop} [Decidable p] {α : Sort u} {t : p → α} {e : ¬ p → α}
    (h : ¬ p) : (if hp : p then t hp else e hp) = e h := by
  unfold dite
  cases ‹Decidable p› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem ite_pos0 {p : Prop} [Decidable p] {α : Sort u} {t e : α}
    (h : p) : (if p then t else e) = t := by
  unfold ite
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem ite_neg0 {p : Prop} [Decidable p] {α : Sort u} {t e : α}
    (h : ¬ p) : (if p then t else e) = e := by
  unfold ite
  cases ‹Decidable p› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem nat_modCore_go_step (y : Nat) (hy : 0 < y) (fuel x : Nat) (hfuel : x < fuel + 1) :
    Nat.modCore.go y hy (fuel + 1) x hfuel =
      if h : y ≤ x then
        Nat.modCore.go y hy fuel (x - y) (Nat.lt_of_lt_of_le (nat_sub_lt_of_pos_le hy h) (Nat.le_of_lt_succ hfuel))
      else x :=
  rfl

private theorem nat_div_go_step (y : Nat) (hy : 0 < y) (fuel x : Nat) (hfuel : x < fuel + 1) :
    Nat.div.go y hy (fuel + 1) x hfuel =
      if h : y ≤ x then
        Nat.div.go y hy fuel (x - y) (Nat.lt_of_lt_of_le (nat_sub_lt_of_pos_le hy h) (Nat.le_of_lt_succ hfuel)) + 1
      else 0 :=
  rfl

private theorem nat_div_add_mod_go (y : Nat) (hy : 0 < y) :
    (fuel x : Nat) → (hfuel : x < fuel) →
      y * Nat.div.go y hy fuel x hfuel + Nat.modCore.go y hy fuel x hfuel = x
  | 0, _, hfuel => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1, x, hfuel => by
      rw [nat_div_go_step, nat_modCore_go_step]
      match nat_lt_or_ge x y with
      | Or.inl hlt =>
          have hnot : ¬ y ≤ x := nat_not_le_of_lt hlt
          rw [dite_neg0 hnot, dite_neg0 hnot, Nat.mul_zero, Nat.zero_add]
      | Or.inr hle =>
          rw [dite_pos0 hle, dite_pos0 hle]
          have hsub_lt : x - y < fuel :=
            Nat.lt_of_lt_of_le (nat_sub_lt_of_pos_le hy hle) (Nat.le_of_lt_succ hfuel)
          have ih := nat_div_add_mod_go y hy fuel (x - y) hsub_lt
          change y * (Nat.div.go y hy fuel (x - y) hsub_lt + 1) +
            Nat.modCore.go y hy fuel (x - y) hsub_lt = x
          rw [Nat.left_distrib, Nat.mul_one,
              Nat.add_assoc (y * Nat.div.go y hy fuel (x - y) hsub_lt) y _,
              Nat.add_comm y (Nat.modCore.go y hy fuel (x - y) hsub_lt),
              ← Nat.add_assoc, ih, nat_sub_add_cancel hle]

theorem nat_div_add_mod (x y : Nat) : y * (x / y) + x % y = x := by
  cases x with
  | zero =>
      change y * Nat.div 0 y + 0 = 0
      unfold Nat.div
      match y with
      | 0 =>
          rw [dite_neg0 (Nat.lt_irrefl 0), Nat.mul_zero]
      | y + 1 =>
          have hy : 0 < y + 1 := Nat.zero_lt_succ y
          rw [dite_pos0 hy, nat_div_go_step, dite_neg0 (nat_not_le_of_lt hy), Nat.mul_zero]
  | succ n =>
      change y * Nat.div (n + 1) y + (if y ≤ n + 1 then Nat.modCore (n + 1) y else n + 1) = n + 1
      match y with
      | 0 =>
          unfold Nat.div Nat.modCore
          rw [dite_neg0 (Nat.lt_irrefl 0), Nat.zero_mul, Nat.zero_add,
              ite_pos0 (Nat.zero_le _), dite_neg0 (Nat.lt_irrefl 0)]
      | y + 1 =>
          have hy : 0 < y + 1 := Nat.zero_lt_succ y
          match nat_lt_or_ge (n + 1) (y + 1) with
          | Or.inl hlt =>
              have hnot : ¬ y + 1 ≤ n + 1 := nat_not_le_of_lt hlt
              rw [ite_neg0 hnot]
              unfold Nat.div
              rw [dite_pos0 hy, nat_div_go_step, dite_neg0 hnot, Nat.mul_zero, Nat.zero_add]
          | Or.inr hle =>
              rw [ite_pos0 hle]
              unfold Nat.div Nat.modCore
              rw [dite_pos0 hy, dite_pos0 hy]
              exact nat_div_add_mod_go (y + 1) hy (n + 2) (n + 1) (Nat.lt_succ_self _)

theorem nat_mod_eq_of_lt {a b : Nat} (h : a < b) : a % b = a := by
  cases a with
  | zero => rfl
  | succ n =>
      change (if b ≤ n + 1 then Nat.modCore (n + 1) b else n + 1) = n + 1
      exact ite_neg0 (nat_not_le_of_lt h)

theorem nat_mod_self (k : Nat) : k % k = 0 := by
  cases k with
  | zero => rfl
  | succ n =>
      change (if n + 1 ≤ n + 1 then Nat.modCore (n + 1) (n + 1) else n + 1) = 0
      rw [ite_pos0 (Nat.le_refl _)]
      unfold Nat.modCore
      have hy : 0 < n + 1 := Nat.zero_lt_succ n
      rw [dite_pos0 hy, nat_modCore_go_step, dite_pos0 (Nat.le_refl _)]
      cases n with
      | zero => rfl
      | succ m =>
          rw [nat_modCore_go_step]
          have hnot : ¬ (m + 2) ≤ (m + 2) - (m + 2) := by
            rw [Nat.sub_self]; exact nat_not_le_of_lt (Nat.zero_lt_succ _)
          rw [dite_neg0 hnot, Nat.sub_self]

private theorem nat_modCore_go_fuel_indep (y : Nat) (hy : 0 < y) :
    (f1 f2 x : Nat) → (h1 : x < f1) → (h2 : x < f2) →
      Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2
  | 0, _, _, h1, _ => False.elim (Nat.not_lt_zero _ h1)
  | _, 0, _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | f1 + 1, f2 + 1, x, h1, h2 => by
      rw [nat_modCore_go_step, nat_modCore_go_step]
      match nat_lt_or_ge x y with
      | Or.inl hlt =>
          have hnot := nat_not_le_of_lt hlt
          rw [dite_neg0 hnot, dite_neg0 hnot]
      | Or.inr hle =>
          rw [dite_pos0 hle, dite_pos0 hle]
          exact nat_modCore_go_fuel_indep y hy f1 f2 (x - y) _ _

theorem nat_mod_add_self (a b : Nat) (hb : 0 < b) : (a + b) % b = a % b := by
  have hpos : 0 < a + b := Nat.lt_of_lt_of_le hb (Nat.le_add_left b a)
  cases hab : a + b with
  | zero => rw [hab] at hpos; exact False.elim (Nat.not_lt_zero _ hpos)
  | succ n =>
      change (if b ≤ n + 1 then Nat.modCore (n + 1) b else n + 1) = a % b
      have hle : b ≤ n + 1 := by rw [← hab]; exact Nat.le_add_left b a
      rw [ite_pos0 hle]
      unfold Nat.modCore
      rw [dite_pos0 hb, nat_modCore_go_step, dite_pos0 hle]
      have hsub : (n + 1) - b = a := by rw [← hab, nat_add_sub_cancel]
      have hgo : Nat.modCore.go b hb (n + 1) ((n + 1) - b)
          (Nat.lt_of_lt_of_le (nat_sub_lt_of_pos_le hb hle) (Nat.le_of_lt_succ (Nat.lt_succ_self (n + 1)))) =
          Nat.modCore.go b hb (a + 1) a (Nat.lt_succ_self a) := by
        cases hsub
        exact nat_modCore_go_fuel_indep b hb (n + 1) ((n + 1) - b + 1) ((n + 1) - b) _ _
      rw [hgo]
      cases a with
      | zero =>
          rw [nat_modCore_go_step, dite_neg0 (nat_not_le_of_lt hb)]; rfl
      | succ m =>
          change Nat.modCore.go b hb (m + 2) (m + 1) (Nat.lt_succ_self _) =
            if b ≤ m + 1 then Nat.modCore (m + 1) b else m + 1
          match nat_lt_or_ge (m + 1) b with
          | Or.inl hlt =>
              have hnot := nat_not_le_of_lt hlt
              rw [ite_neg0 hnot, nat_modCore_go_step, dite_neg0 hnot]
          | Or.inr hle' =>
              rw [ite_pos0 hle']
              unfold Nat.modCore
              rw [dite_pos0 hb]

theorem nat_double_mod_two : (m : Nat) → (m + m) % 2 = 0
  | 0 => rfl
  | m + 1 => by
      have h : (m + 1) + (m + 1) = (m + m) + 2 := by
        change ((m + 1) + m) + 1 = (m + m) + 2
        rw [Nat.succ_add]
      rw [h, nat_mod_add_self (m + m) 2 (Nat.zero_lt_succ 1)]
      exact nat_double_mod_two m

theorem int_add_self_eq_zero : (x : Int) → x + x = 0 → x = 0
  | Int.ofNat 0, _       => rfl
  | Int.ofNat (n + 1), h => by
      change Int.ofNat ((n + 1) + (n + 1)) = Int.ofNat 0 at h
      exact nomatch h
  | Int.negSucc n, h => by
      change Int.negSucc (n + n + 1) = Int.ofNat 0 at h
      exact nomatch h

theorem int_mul_eq_zero : {a b : Int} → a * b = 0 → a = 0 ∨ b = 0
  | Int.ofNat 0, _, _ => Or.inl rfl
  | _, Int.ofNat 0, _ => Or.inr rfl
  | Int.ofNat (m + 1), Int.ofNat (n + 1), h => by
      change Int.ofNat ((m + 1) * n + (m + 1)) = Int.ofNat 0 at h
      exact nomatch h
  | Int.ofNat (m + 1), Int.negSucc n, h => by
      change Int.negOfNat ((m + 1) * n + (m + 1)) = Int.ofNat 0 at h
      change Int.negSucc ((m + 1) * n + m) = Int.ofNat 0 at h
      exact nomatch h
  | Int.negSucc m, Int.ofNat (n + 1), h => by
      change Int.negOfNat ((m + 1) * n + (m + 1)) = Int.ofNat 0 at h
      change Int.negSucc ((m + 1) * n + m) = Int.ofNat 0 at h
      exact nomatch h
  | Int.negSucc m, Int.negSucc n, h => by
      change Int.ofNat ((m + 1) * n + (m + 1)) = Int.ofNat 0 at h
      exact nomatch h

theorem int_sq_nonneg_0 : (a : Int) → (0 : Int) ≤ a * a
  | Int.ofNat n   => Int.NonNeg.mk (n * n)
  | Int.negSucc n => Int.NonNeg.mk ((n + 1) * (n + 1))

theorem int_add_nonneg_0 : {a b : Int} → (0 : Int) ≤ a → (0 : Int) ≤ b → (0 : Int) ≤ a + b
  | Int.ofNat m, Int.ofNat n, _, _ => Int.NonNeg.mk (m + n)
  | Int.negSucc _, _, ha, _        => False.elim (by cases ha)
  | _, Int.negSucc _, _, hb        => False.elim (by cases hb)

theorem int_add_nonneg_eq_zero : {a b : Int} → (0 : Int) ≤ a → (0 : Int) ≤ b → a + b = 0 → a = 0 ∧ b = 0
  | Int.ofNat m, Int.ofNat n, _, _, h => by
      have hmn : m + n = 0 := Int.ofNat.inj h
      have ⟨hm, hn⟩ := nat_eq_of_add_eq_zero hmn
      rw [hm, hn]; exact ⟨rfl, rfl⟩
  | Int.negSucc _, _, ha, _, _ => False.elim (by cases ha)
  | _, Int.negSucc _, _, hb, _ => False.elim (by cases hb)

theorem int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 :=
  match int_mul_eq_zero h with
  | Or.inl ha => ha
  | Or.inr ha => ha

theorem list_length_append0 {α : Type} : (xs ys : List α) → (xs ++ ys).length = xs.length + ys.length
  | [], ys      => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
      change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
      rw [list_length_append0 xs ys, Nat.succ_add]

theorem list_length_map0 {α β : Type} (f : α → β) : (l : List α) → (l.map f).length = l.length
  | []      => rfl
  | _ :: xs => congrArg Nat.succ (list_length_map0 f xs)

theorem list_map_append0 {α β : Type} (f : α → β) : (xs ys : List α) →
    (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _       => rfl
  | x :: xs, ys => congrArg (List.cons (f x)) (list_map_append0 f xs ys)

theorem list_map_map0 {α β γ : Type} (g : β → γ) (f : α → β) : (l : List α) →
    (l.map f).map g = l.map (fun x => g (f x))
  | []      => rfl
  | x :: xs => congrArg (List.cons (g (f x))) (list_map_map0 g f xs)

theorem list_map_congr0 {α β : Type} (l : List α) (f g : α → β) (h : ∀ x, f x = g x) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      change f a :: as.map f = g a :: as.map g
      rw [h a, ih]

end IdentityGenerator.ConstructiveRing
