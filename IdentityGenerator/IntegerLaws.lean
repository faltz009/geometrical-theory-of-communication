import IdentityGenerator.ConstructiveRing

/-!
Prove the ring laws for Lean’s built-in integers using differences of naturals.
The final equality by reflexivity checks that only the proofs changed.
-/

open Lean.Grind IdentityGenerator.ConstructiveRing
namespace IdentityGenerator.IntegerLaws

private abbrev D := Int.subNatNat
private abbrev N := Int.ofNat

-- Removing one unit from each side preserves the represented integer.
private theorem down (a b : Nat) : D (a+1) (b+1) = D a b := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

private theorem pos (a : Nat) : D a 0 = N a := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

private theorem neg (b : Nat) : D 0 b = -N b := by cases b <;> rfl

private theorem repr (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat n => exact ⟨n, 0, (pos n).symm⟩
  | negSucc n => exact ⟨0, n+1, rfl⟩

private theorem flip : ∀ a b, -D a b = D b a
  | a, 0 => by rw [pos, neg]
  | 0, b+1 => by rw [neg, pos, Int.neg_neg]
  | a+1, b+1 => by rw [down, down, flip a b]

private theorem shift (a b : Nat) : ∀ c, D (a+c) (b+c) = D a b
  | 0 => rfl
  | c+1 => (down (a+c) (b+c)).trans (shift a b c)

private theorem comm (x y : Int) : x + y = y + x := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.add_comm _ _)
  · rfl
  · rfl
  · exact congrArg Int.negSucc (congrArg Nat.succ (Nat.add_comm _ _))

private theorem addN (a : Nat) : ∀ c d, N a + D c d = D (a+c) d
  | c, 0 => by rw [pos, pos]; rfl
  | 0, d+1 => rfl
  | c+1, d+1 => by rw [down, addN a c d]; exact (down (a+c) d).symm

private theorem addNeg (a : Nat) : ∀ c d, -N a + D c d = D c (a+d)
  | c, 0 => by rw [pos, comm, ← neg, addN]; rfl
  | 0, d+1 => by
    cases a with
    | zero => rw [Nat.zero_add]; rfl
    | succ a =>
      change Int.negSucc (a + d + 1) = D 0 (a+1+(d+1))
      rw [Nat.succ_add]; rfl
  | c+1, d+1 => by rw [down, addNeg a c d]; exact (down c (a+d)).symm

private theorem addD : ∀ a b c d, D a b + D c d = D (a+c) (b+d)
  | a, 0, c, d => by rw [pos, addN, Nat.zero_add]
  | 0, b+1, c, d => by rw [neg, addNeg, Nat.zero_add]
  | a+1, b+1, c, d => by rw [down, addD a b c d, Nat.succ_add, Nat.succ_add, down]

private theorem assoc (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a,b,rfl⟩ := repr x
  obtain ⟨c,d,rfl⟩ := repr y
  obtain ⟨e,f,rfl⟩ := repr z
  rw [addD, addD, addD, addD, Nat.add_assoc, Nat.add_assoc]

private theorem cancel (x : Int) : -x + x = 0 := by
  obtain ⟨a,b,rfl⟩ := repr x
  rw [flip, addD, Nat.add_comm b a]
  have h := shift 0 0 (a+b)
  rw [Nat.zero_add] at h
  exact h

private theorem mulComm (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.mul_comm _ _)
  · exact congrArg Int.negOfNat (Nat.mul_comm _ _)
  · exact congrArg Int.negOfNat (Nat.mul_comm _ _)
  · exact congrArg Int.ofNat (Nat.mul_comm _ _)

private theorem mulNeg (x y : Int) : -x * y = -(x*y) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => change (0 : Int) * y = -(0 * y); rw [mulComm, Int.mul_zero]; rfl
    | succ n =>
      cases y with
      | ofNat _ => rfl
      | negSucc m => exact (Int.neg_neg (N ((n+1)*(m+1)))).symm
  | negSucc n =>
    cases y with
    | ofNat m => exact (Int.neg_neg (N ((n+1)*m))).symm
    | negSucc _ => rfl

private theorem negAdd (x y : Int) : -(x+y) = -x + -y := by
  obtain ⟨a,b,rfl⟩ := repr x
  obtain ⟨c,d,rfl⟩ := repr y
  rw [addD, flip, flip, flip, addD]

private theorem mulD (m : Nat) : ∀ a b, N m * D a b = D (m*a) (m*b)
  | a, 0 => by rw [pos, Nat.mul_zero, pos]; rfl
  | 0, b+1 => by rw [Nat.mul_zero, neg (m*(b+1))]; rfl
  | a+1, b+1 => by rw [down, mulD m a b, Nat.mul_succ, Nat.mul_succ, shift]

-- Extend a law from natural numbers to integers by proving it respects negation.
private theorem extend {P : Int → Prop} (base : ∀ n, P (N n)) (step : ∀ x, P x → P (-x)) :
    ∀ x, P x
  | .ofNat n => base n
  | .negSucc n => step (N (n+1)) (base (n+1))

private theorem distrib (x y z : Int) : x * (y+z) = x*y+x*z := by
  induction x using extend with
  | base m =>
    obtain ⟨a,b,rfl⟩ := repr y
    obtain ⟨c,d,rfl⟩ := repr z
    rw [addD, mulD, mulD, mulD, addD, Nat.mul_add, Nat.mul_add]
  | step t ih => rw [mulNeg, mulNeg t y, mulNeg t z, ih, negAdd]

private theorem mulAssoc (x y z : Int) : x*y*z = x*(y*z) := by
  induction x using extend with
  | step t ih => rw [mulNeg, mulNeg, mulNeg, ih]
  | base m =>
    induction y using extend with
    | step t ih =>
      rw [mulComm (N m) (-t), mulNeg, mulNeg, mulNeg t z, mulComm (N m) (-(t*z)), mulNeg,
          mulComm t (N m), ih, mulComm (t*z)]
    | base n =>
      obtain ⟨a,b,rfl⟩ := repr z
      have ma (k : Nat) : m*n*k = m*(n*k) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Nat.mul_succ, Nat.mul_succ n, Nat.mul_add, ih]
      change N (m*n) * D a b = _
      rw [mulD, mulD n, mulD, ma, ma]

private theorem power (x : Int) (n : Nat) : x ^ (n+1) = x^n*x := by
  cases x with
  | ofNat _ => rfl
  | negSucc m =>
    have parity : ∀ k : Nat, (k%2 = 0 ∧ (k+1)%2 = 1) ∨ (k%2 = 1 ∧ (k+1)%2 = 0) := by
      intro k
      induction k with
      | zero => exact .inl ⟨rfl,rfl⟩
      | succ k ih =>
        have h := nat_mod_add_self k 2 (Nat.succ_pos _)
        rcases ih with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact .inr ⟨hb,h.trans ha⟩
        · exact .inl ⟨hb,h.trans ha⟩
    change (if (n+1)%2 = 0 then N ((m+1)^(n+1)) else -N ((m+1)^(n+1))) =
      (if n%2 = 0 then N ((m+1)^n) else -N ((m+1)^n)) * Int.negSucc m
    rcases parity n with ⟨a,b⟩ | ⟨a,b⟩
    · rw [ite_pos0 a, ite_neg0 (fun h => Nat.noConfusion (b.symm.trans h))]; rfl
    · rw [ite_pos0 b, ite_neg0 (fun h => Nat.noConfusion (a.symm.trans h)), mulNeg]
      exact (Int.neg_neg (N ((m+1)^(n+1)))).symm

-- Only the importing proof modules select this instance, each locally.
@[instance_reducible] def ring : CommRing Int where
  nsmul := ⟨(· * ·)⟩
  add_assoc := assoc
  add_comm := comm
  add_zero := Int.add_zero
  neg_add_cancel := cancel
  mul_assoc := mulAssoc
  mul_comm := mulComm
  mul_one a := (mulComm a 1).trans (Int.one_mul a)
  one_mul := Int.one_mul
  left_distrib := distrib
  right_distrib a b c := by rw [mulComm, distrib, mulComm c a, mulComm c b]
  zero_mul a := (mulComm 0 a).trans (Int.mul_zero a)
  mul_zero := Int.mul_zero
  pow_zero x := by cases x <;> rfl
  pow_succ := power
  ofNat_succ _ := by rfl
  sub_eq_add_neg _ _ := Int.sub_eq_add_neg
  neg_zsmul := mulNeg

example : ring = Lean.Grind.instCommRingInt := rfl
end IdentityGenerator.IntegerLaws
