import Qpf

/-!
# Dependent pairs and dependent constructor binders
-/

universe u

/-- A `Sigma`-typed argument, whose second component is functorial -/
codata SigmaTree (I : Type u) (O : I → Type u) ρ where
  | ret : ρ → SigmaTree I O ρ
  | vis : ((e : I) × (O e → SigmaTree I O ρ)) → SigmaTree I O ρ

/-- The type of `k` depends on `e` -/
codata CTree (I : Type u) (O : I → Type u) ρ where
  | ret (r : ρ)
  | tau (t : CTree I O ρ)
  | vis (e : I) (k : O e → CTree I O ρ)

/--
info: @CTree.vis : {I : Type u_1} → {O : I → Type u_1} → {ρ : Type u_1} → (e : I) → (O e → CTree I O ρ) → CTree I O ρ
-/
#guard_msgs in
  #check @CTree.vis

/-- `α`, `ε α` and the domain of `k` live in a smaller universe than `Type` itself -/
codata EventTree (ε : Type → Type) ρ where
  | ret (r : ρ)
  | tau (t : EventTree ε ρ)
  | vis {α : Type} (e : ε α) (k : α → EventTree ε ρ)

/--
info: @EventTree.vis : {ε : Type → Type} → {ρ : Type 1} → {α : Type} → ε α → (α → EventTree ε ρ) → EventTree ε ρ
-/
#guard_msgs in
  #check @EventTree.vis

example (ε : Type → Type) (e : ε Nat) : EventTree ε (ULift Nat) := .vis e (.ret ⟨·⟩)

/-- A live, non-dependent binder in between dependent ones -/
data W (A : Type) (B : A → Type) ρ where
  | sup (a : A) (r : ρ) (f : B a → W A B ρ)

/-- info: @W.sup : {A ρ : Type} → {B : A → Type} → (a : A) → ρ → (B a → W A B ρ) → W A B ρ -/
#guard_msgs in
  #check @W.sup

/-- The same dependency, with the constructor given as a type -/
codata ArrowTree (ε : Type u → Type u) ρ where
  | ret : ρ → ArrowTree ε ρ
  | vis : {α : Type u} → ε α → (α → ArrowTree ε ρ) → ArrowTree ε ρ

/--
info: @ArrowTree.vis : {ε : Type u_1 → Type u_1} →
  {ρ : Type (u_1 + 1)} → {α : Type u_1} → ε α → (α → ArrowTree ε ρ) → ArrowTree ε ρ
-/
#guard_msgs in
  #check @ArrowTree.vis

/-- Dependent functions, over an index in a smaller (`vis`) and in the same (`all`) universe -/
codata PiTree (I : Type u) (O : I → Type u) (ε : Type u → Type u) ρ where
  | ret (r : ρ)
  | vis (k : (i : I) → O i → PiTree I O ε ρ)
  | all (k : (α : Type u) → ε α → PiTree I O ε ρ)

/--
info: @PiTree.vis : {I : Type u_1} →
  {O : I → Type u_1} →
    {ε : Type u_1 → Type u_1} → {ρ : Type (u_1 + 1)} → ((i : I) → O i → PiTree I O ε ρ) → PiTree I O ε ρ
-/
#guard_msgs in
  #check @PiTree.vis

-- The `qpf` command names its instance `instMvQPFUncurried`, which `Test.Comp` also defines at the root
namespace DepQpf
qpf DepFun α := (n : Nat) → Fin n → α
qpf DepPair α := (n : Nat) × (Fin n → α)

example : DepPair Nat := ⟨2, fun i => i.val⟩
end DepQpf

/--
error: The type of a variable that a constructor argument depends on may not contain live variables:
  List ρ
-/
#guard_msgs in
codata LiveFst ρ where
  | mk (l : List ρ) (i : Fin l.length) (t : LiveFst ρ)

/-- error: No later binder depends on this implicit binder -/
#guard_msgs in
codata UnusedImplicit ρ where
  | mk {n : Nat} (r : ρ) (t : UnusedImplicit ρ)

/-!
## Recursors
An argument of the recursive type, or a function into it, gives an induction hypothesis
-/

/--
info: @W.ind : ∀ {A : Type} {B : A → Type} {ρ : Type} {motive : W A B ρ → Prop},
  (∀ (a : A) (r : ρ) (f : B a → W A B ρ), (∀ (x : B a), motive (f x)) → motive (W.sup a r f)) →
    ∀ (val : W A B ρ), motive val
-/
#guard_msgs in
  #check @W.ind

example {P : W A B ρ → Prop} (h : ∀ a r f, (∀ b, P (f b)) → P (.sup a r f)) (t : W A B ρ) : P t := by
  induction t with
  | sup a r f ih => exact h a r f ih

example (t : W A B ρ) : ∃ a r f, t = .sup a r f := by
  cases t with
  | sup a r f => exact ⟨a, r, f, rfl⟩

/-- An implicit binder, over a smaller universe, and direct recursion in- and outside of the pair -/
data FinTree (ε : Type → Type) ρ where
  | ret (r : ρ)
  | tau (t : FinTree ε ρ)
  | vis {α : Type} (e : ε α) (k : α → FinTree ε ρ) (t : FinTree ε ρ)

/--
info: @FinTree.rec : {ε : Type → Type} →
  {ρ : Type 1} →
    {motive : FinTree ε ρ → Type 1} →
      ((x : ρ) → motive (FinTree.ret x)) →
        ((x : FinTree ε ρ) → motive x → motive x.tau) →
          ({α : Type} →
              (e : ε α) →
                (k : α → FinTree ε ρ) →
                  (t : FinTree ε ρ) → ((x : α) → motive (k x)) → motive t → motive (FinTree.vis e k t)) →
            (val : FinTree ε ρ) → motive val
-/
#guard_msgs in
  #check @FinTree.rec

example {P : FinTree ε ρ → Prop} (ret : ∀ r, P (.ret r)) (tau : ∀ t, P t → P (.tau t))
    (vis : ∀ {α} (e : ε α) k t, (∀ a, P (k a)) → P t → P (.vis e k t)) (t : FinTree ε ρ) : P t := by
  induction t with
  | ret r => exact ret r
  | tau t ih => exact tau t ih
  | vis e k t ihk iht => exact vis e k t ihk iht

/-- Functions into the recursive type that are dependent, or not in a constructor with dependent binders -/
data Branch (I : Type) (O : I → Type) α where
  | leaf : α → Branch I O α
  | nat : (Nat → Branch I O α) → Branch I O α
  | dep (k : (i : I) → O i → Branch I O α)

example {P : Branch I O α → Prop} (leaf : ∀ a, P (.leaf a)) (nat : ∀ f, (∀ n, P (f n)) → P (.nat f))
    (dep : ∀ k, (∀ i o, P (k i o)) → P (.dep k)) (t : Branch I O α) : P t := by
  induction t with
  | leaf a => exact leaf a
  | nat f ih => exact nat f ih
  | dep k ih => exact dep k ih

/-- A dependent function over an index in a smaller universe -/
data AllTree (ε : Type → Type) ρ where
  | ret (r : ρ)
  | all (k : (α : Type) → ε α → AllTree ε ρ)

example {P : AllTree ε ρ → Prop} (ret : ∀ r, P (.ret r))
    (all : ∀ k, (∀ α e, P (k α e)) → P (.all k)) (t : AllTree ε ρ) : P t := by
  induction t with
  | ret r => exact ret r
  | all k ih => exact all k ih

/-- Binders with the name of their constructor, and with the names that the recursors use
    themselves; and a recursive result in parentheses -/
data Shadow (A : Type) (B : A → Type) ρ where
  | mk (mk : A) (motive : B mk) (ih w : ρ) (proof : B mk → (Shadow A B ρ)) (val x : ρ)

example {P : Shadow A B ρ → Prop} (h : ∀ a b r s f v x, (∀ y, P (f y)) → P (.mk a b r s f v x))
    (t : Shadow A B ρ) : P t := by
  induction t with
  | mk a b r s f v x ih => exact h a b r s f v x ih

/-- info: 'W.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
  #print axioms W.rec

/-- info: 'FinTree.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
  #print axioms FinTree.ind

/-!
## Computation rules
`data` generates the computation rule `rec_c` of `rec` for every constructor `c`.
`casesType` computes by `MvQPF.Fix.drec_mk`
-/

example {motive : W A B ρ → Type}
    (sup : ∀ a r f, (∀ x, motive (f x)) → motive (.sup a r f)) (a r f) :
    @W.rec A B ρ motive sup (.sup a r f) = sup a r f fun x => @W.rec A B ρ motive sup (f x) :=
  W.rec_sup sup a r f

example {motive : W A B ρ → Type} (sup : ∀ a r f, motive (.sup a r f)) (a r f) :
    @W.casesType A B ρ motive sup (.sup a r f) = sup a r f :=
  eq_of_heq (MvQPF.Fix.drec_mk _ _)

/-- On a closed term: the length of the path along `true` -/
example : @W.rec Bool (fun b => if b then Unit else Empty) Nat (fun _ => Nat)
    (fun a _ _ ih => match a with | true => ih () + 1 | false => 0)
    (.sup true 7 fun _ => .sup false 3 nofun) = 1 := by
  simp [W.rec_sup]

section
variable {ε : Type → Type} {ρ : Type 1} {motive : FinTree ε ρ → Type 1}
  (ret : ∀ r, motive (.ret r)) (tau : ∀ t, motive t → motive (.tau t))
  (vis : ∀ {α} (e : ε α) k t, (∀ a, motive (k a)) → motive t → motive (.vis e k t))

local notation "rec" => @FinTree.rec ε ρ motive ret tau @vis

example (r) : rec (.ret r) = ret r :=
  FinTree.rec_ret ret tau @vis r

example (t) : rec (.tau t) = tau t (rec t) :=
  FinTree.rec_tau ret tau @vis t

/-- With an implicit argument `α` -/
example {α} (e : ε α) (k t) : rec (.vis e k t) = vis e k t (fun a => rec (k a)) (rec t) :=
  FinTree.rec_vis ret tau @vis e k t
end

example {motive : Branch I O α → Type} (leaf : ∀ a, motive (.leaf a))
    (nat : ∀ f, (∀ n, motive (f n)) → motive (.nat f))
    (dep : ∀ k, (∀ i o, motive (k i o)) → motive (.dep k)) (k) :
    @Branch.rec I O α motive leaf nat dep (.dep k)
      = dep k fun i o => @Branch.rec I O α motive leaf nat dep (k i o) :=
  Branch.rec_dep leaf nat dep k

/-- With an argument that has the name of the constructor -/
example {motive : Shadow A B ρ → Type}
    (mk : ∀ a b r s f v x, (∀ y, motive (f y)) → motive (.mk a b r s f v x)) (a b r s f v x) :
    @Shadow.rec A B ρ motive mk (.mk a b r s f v x)
      = mk a b r s f v x fun y => @Shadow.rec A B ρ motive mk (f y) :=
  Shadow.rec_mk mk a b r s f v x

/-- info: 'FinTree.rec_vis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
  #print axioms FinTree.rec_vis

/-!
## Large constructors
The functor of a constructor is printed and elaborated again, so it has to be printed in full
-/

/-- Eight packed binders: more than `pp.maxSteps` allows by default -/
data Wide (A : Type) (B : A → Type) ρ where
  | mk (a : A) (b : B a) (t : Wide A B ρ) (c : B a) (r : ρ) (k : B a → Wide A B ρ) (d : A) (s : ρ)

example {P : Wide A B ρ → Prop}
    (h : ∀ a b t c r k d s, P t → (∀ x, P (k x)) → P (.mk a b t c r k d s)) (t : Wide A B ρ) :
    P t := by
  induction t with
  | mk a b t c r k d s iht ihk => exact h a b t c r k d s iht ihk

/-- Sixteen: nested deeper than `pp.deepTerms.threshold` -/
codata Deep (A : Type) (B : A → Type) ρ where
  | mk (a : A) (b₁ : B a) (r₁ : ρ) (b₂ : B a) (r₂ : ρ) (b₃ : B a) (r₃ : ρ) (b₄ : B a) (r₄ : ρ)
      (b₅ : B a) (r₅ : ρ) (b₆ : B a) (r₆ : ρ) (b₇ : B a) (r₇ : ρ) (k : B a → Deep A B ρ)

/-- A proof inside the type of an argument, which `pp.proofs` hides by default -/
codata WithProof ρ where
  | mk (i : Fin (⟨3, Nat.succ_pos 2⟩ : { n : Nat // n > 0 }).val) (r : ρ) (t : WithProof ρ)

/-!
## Propositions
An argument has to be a `Type`. A proposition is rejected, and can be wrapped in `PLift`
-/

set_option pp.mvars false in
/--
error: Application type mismatch: The argument
  1 = 1
has type
  Prop
of sort `Type` but is expected to have type
  Type _
of sort `Type (_ + 1)` in the application
  PropArrow.Shape ρ x✝ ℕ (1 = 1)
-/
#guard_msgs in
codata PropArrow ρ where
  | mk : Nat → (1 = 1) → PropArrow ρ → PropArrow ρ

set_option pp.mvars false in
/--
error: Application type mismatch: The argument
  fun h => x✝
has type
  n < 5 → Type _
but is expected to have type
  ?_ n → Type _
in the application
  (_ : n < 5) × x✝
-/
#guard_msgs in
codata PropBinder ρ where
  | mk (n : Nat) (h : n < 5) (t : PropBinder ρ)

codata PLiftBinder ρ where
  | mk (n : Nat) (h : PLift (n < 5)) (t : PLiftBinder ρ)
