/-!
# Layer 1 — Relational Laws (Before Numbers, Before Geometry)

Starting solely from Lean 4's core primitives (`Eq`, `→`, `inductive` — zero
Mathlib, zero custom axioms), this file formalizes the two mirrored operational
laws at the base of the program:

1. **Law 1 (Existence is Interaction):** Whatever cannot connect to an observer
   (a fixed reference / measurement apparatus inside the world) by any finite
   chain of interactions is strictly unobservable; defining operational existence
   by interaction reachability closes reality into a single connected web (no
   isolated Platonic realm, no external vantage point).
2. **Law 2 (Coherence Requires Directionality):** Static self-negation is
   impossible (`¬(P ↔ ¬P)`), and any frozen self-encoding hits Lawvere's
   diagonal wall. Introducing a directed step (`t → t + 1`) resolves the Liar
   paradox into a unique 2-cycle loop, stepping up a frame (`Option A`) escapes
   the frozen wall, retaining a reference (`R_{t+1} = F(R_t, X_t)`) is
   necessary for history-dependence, and distinguishing directed interaction
   order requires breaking commutativity.
-/

namespace IdentityGenerator.RelationalLaws

/-! ## 1. Law 1 — Existence is Interaction -/

/-- A finite chain of interactions connecting `a` to `b` in an interaction graph `I`. -/
inductive Reachable {S : Type} (I : S → S → Prop) : S → S → Prop where
  | refl (a : S) : Reachable I a a
  | step {a b c : S} : Reachable I a b → I b c → Reachable I a c

theorem Reachable.trans {S : Type} {I : S → S → Prop} {a b c : S}
    (hab : Reachable I a b) (hbc : Reachable I b c) : Reachable I a c := by
  induction hbc with
  | refl => exact hab
  | step _ hstep ih => exact Reachable.step ih hstep

theorem Reachable.symm {S : Type} {I : S → S → Prop}
    (hsym : ∀ x y, I x y → I y x) {a b : S} (hab : Reachable I a b) :
    Reachable I b a := by
  induction hab with
  | refl => exact Reachable.refl _
  | step _ hstep ih =>
      exact Reachable.trans (Reachable.step (Reachable.refl _) (hsym _ _ hstep)) ih

/-- Operational existence relative to an observer `o`: reachable through a
    finite chain of interactions from `o`. -/
def ExistsFor {S : Type} (I : S → S → Prop) (o x : S) : Prop :=
  Reachable I o x

/-- **No isolated Platonic realm:** If a domain `P` cannot be entered by any
    interaction from outside `P`, and the observer `o` sits outside `P`, then
    no entity in `P` can ever become observable via any finite interaction chain. -/
theorem disconnected_is_unobservable {S : Type} {I : S → S → Prop}
    (P : S → Prop) (o : S)
    (hOutside : ¬ P o)
    (hSealed : ∀ a b, ¬ P a → I a b → ¬ P b) :
    ∀ y, P y → ¬ ExistsFor I o y := by
  have hnot : ∀ {y}, Reachable I o y → ¬ P y := by
    intro y hreach
    induction hreach with
    | refl => exact hOutside
    | step _ hstep ih => exact hSealed _ _ ih hstep
  intro y hy hreach
  exact hnot hreach hy

/-- **Single connected web (closes the "two disconnected universes" loophole):**
    When interaction links are mutually traversable, any two entities that
    operationally exist for observer `o` belong to one connected web and can
    interact with each other through a finite chain. -/
theorem connected_world_single_web {S : Type} {I : S → S → Prop}
    (hsym : ∀ x y, I x y → I y x) (o x y : S)
    (hx : ExistsFor I o x) (hy : ExistsFor I o y) :
    Reachable I x y :=
  Reachable.trans (Reachable.symm hsym hx) hy

/-- **Internal observer principle ("Is H₂O inside the water?"):**
    An observation performed from inside reality is an update `act : W → W` of
    the total world state. If the observer's internal state changes during the
    observation, the total world state necessarily changes too. -/
theorem observer_inside_world {W O : Type} (obsState : W → O) (act : W → W) (w : W)
    (hChanged : obsState (act w) ≠ obsState w) :
    act w ≠ w := by
  intro hEq
  exact hChanged (congrArg obsState hEq)

/-- **Self-application closure:** Observing interaction is itself an interaction,
    so the observer trivially witnesses its own operational existence without
    stepping outside the system. -/
theorem self_application_grounded {S : Type} (I : S → S → Prop) (o : S) :
    ExistsFor I o o :=
  Reachable.refl o

/-! ## 2. Law 2 — Coherence Requires Directionality -/

/-- Static self-negation is impossible in propositions. -/
theorem static_liar_impossible_prop (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro ⟨h1, h2⟩
  have hnp : ¬ P := fun hp => h1 hp hp
  exact hnp (h2 hnp)

/-- Static self-negation has no solution in Boolean states. -/
theorem static_liar_impossible_bool : ¬ ∃ b : Bool, b = !b := by
  rintro ⟨b, hb⟩
  cases b <;> cases hb

/-- Adding a directed step (`t → t + 1`) turns the static Liar paradox into a
    constructive, coherent oscillation. -/
def liarLoop : Nat → Bool
  | 0 => true
  | t + 1 => !(liarLoop t)

theorem directed_liar_alternates (t : Nat) : liarLoop (t + 1) ≠ liarLoop t := by
  simp only [liarLoop]
  cases liarLoop t <;> decide

theorem directed_liar_returns (t : Nat) : liarLoop (t + 2) = liarLoop t := by
  simp only [liarLoop]
  cases liarLoop t <;> rfl

theorem directed_liar_unique (f : Nat → Bool)
    (h0 : f 0 = true) (hstep : ∀ t, f (t + 1) = !(f t)) :
    ∀ t, f t = liarLoop t := by
  intro t
  induction t with
  | zero => exact h0
  | succ k ih =>
      rw [hstep k, ih]
      rfl

/-! ## 3. Lawvere's Diagonal Wall and Stepping Up a Frame -/

/-- **Lawvere's Fixed-Point Theorem:** Any surjective self-encoding `A → (A → B)`
    forces every endomap `g : B → B` to have a fixed point. -/
theorem lawvere_fixed_point {A B : Type} (encode : A → (A → B))
    (hsurj : ∀ f : A → B, ∃ a : A, encode a = f) (g : B → B) :
    ∃ b : B, g b = b := by
  obtain ⟨d, hd⟩ := hsurj (fun a => g (encode a a))
  refine ⟨encode d d, ?_⟩
  have h := congrFun hd d
  exact h.symm

/-- **The frozen diagonal wall:** No static system `A` can encode every Boolean
    predicate on itself — the diagonal negation `a ↦ !(encode a a)` always lies
    outside the frozen encoding. -/
theorem no_complete_static_encoding {A : Type} (encode : A → (A → Bool)) :
    ∃ f : A → Bool, ∀ a : A, encode a ≠ f := by
  refine ⟨fun a => !(encode a a), ?_⟩
  intro a ha
  have h := congrFun ha a
  cases hval : encode a a <;> rw [hval] at h <;> cases h

/-- Stepping up one frame (`A → Option A`) adjoins the diagonal observer `none`. -/
def stepUpEncode {A : Type} (encode : A → (A → Bool)) : Option A → (A → Bool)
  | none => fun a => !(encode a a)
  | some a => encode a

/-- **Stepping up resolves the frozen wall:** `stepUpEncode` preserves every
    encoding from the previous frame AND realizes the diagonal predicate that
    was unreachable inside the frozen frame `A`. -/
theorem step_up_breaks_wall {A : Type} (encode : A → (A → Bool)) :
    (∀ a : A, stepUpEncode encode (some a) = encode a) ∧
    (stepUpEncode encode none = fun a => !(encode a a)) ∧
    (∀ a : A, stepUpEncode encode none ≠ encode a) := by
  refine ⟨fun _ => rfl, rfl, ?_⟩
  intro a ha
  have h := congrFun ha a
  dsimp only [stepUpEncode] at h
  cases hval : encode a a <;> rw [hval] at h <;> cases h

/-! ## 4. The Triad, Memory, and Non-Commutativity -/

/-- Iterated relational update `R_{t+1} = F(R_t, X_t)` across an encounter history. -/
def iterateRef {Ref Inp : Type} (F : Ref → Inp → Ref) : Ref → List Inp → Ref
  | r, [] => r
  | r, x :: xs => iterateRef F (F r x) xs

theorem iterateRef_append {Ref Inp : Type} (F : Ref → Inp → Ref)
    (r : Ref) (xs ys : List Inp) :
    iterateRef F r (xs ++ ys) = iterateRef F (iterateRef F r xs) ys := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => exact ih (F r x)

/-- **Memory necessity theorem:** If the update rule `F(R_t, X_t)` ignores the
    retained reference `R_t`, then any two past histories followed by the same
    present encounter yield the exact same state — history is erased. -/
theorem memoryless_forgets_history {Ref Inp : Type} (F : Ref → Inp → Ref)
    (hMemless : ∀ r1 r2 x, F r1 x = F r2 x)
    (r0 : Ref) (h1 h2 : List Inp) (x : Inp) :
    iterateRef F r0 (h1 ++ [x]) = iterateRef F r0 (h2 ++ [x]) := by
  rw [iterateRef_append, iterateRef_append]
  exact hMemless _ _ x

/-- **Algebraic mirror of Law 2:** If an interaction operation is strictly
    commutative (`a * b = b * a`), no observer/probe can distinguish whether
    `a` acted on `b` or `b` acted on `a`. Recording directed order requires
    breaking commutativity. -/
theorem commutative_erases_order {α β : Type} (op : α → α → α)
    (hcomm : ∀ a b, op a b = op b a) (probe : α → β) (a b : α) :
    probe (op a b) = probe (op b a) :=
  congrArg probe (hcomm a b)

end IdentityGenerator.RelationalLaws
