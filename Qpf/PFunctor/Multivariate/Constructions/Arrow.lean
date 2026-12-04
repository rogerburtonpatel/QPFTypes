import Mathlib.Data.QPF.Multivariate.Basic
import Mathlib.Data.QPF.Multivariate.Constructions.Quot
import Mathlib.Tactic.FinCases

import Qpf.Util
import Qpf.PFunctor.Multivariate.Basic

namespace MvQPF

namespace Arrow

  def ArrowPFunctor (x : Type u) : MvPFunctor.{u} 1
    := ⟨PUnit, fun _ => (![x] : TypeVec 1)⟩

  def QpfArrow' (x : Type _) : TypeFun 1
    := (ArrowPFunctor x).Obj

  /--
    A constructor for arrow types `x → y`, which is functorial in `y`
  -/
  abbrev QpfArrow : CurriedTypeFun 2
    := fun x => (QpfArrow' x).curried

  instance : MvFunctor (QpfArrow' x) := by unfold QpfArrow'; infer_instance
  instance : MvQPF (QpfArrow' x) := by unfold QpfArrow'; infer_instance

  abbrev Arrow (x : Type u) : CurriedTypeFun.{u,u} 1
    := (x → ·)

  abbrev Arrow' (x : Type u) : TypeFun.{u,u} 1
    := TypeFun.ofCurried (Arrow x)


  theorem Arrow.eta {α β : Type u} :
    (α → β) = Arrow α β :=
  rfl



  def box (f : Arrow'.{u} α Γ) : (QpfArrow' α Γ)
    := ⟨⟨⟩, fun | 0 => f⟩

  def unbox : QpfArrow' α Γ → Arrow' α Γ
    | ⟨_, f⟩ => f 0

  theorem box_unbox_id (f : QpfArrow' α Γ) :
    box (unbox f) = f :=
  by
    simp[box, unbox]
    apply congrArg;
    funext i
    fin_cases i
    rfl


  theorem unbox_box_id (f : Arrow' α Γ) :
    unbox (box f) = f :=
  by
    rfl

  instance : MvFunctor (Arrow' x) where
    map f a     := unbox <| (ArrowPFunctor x).map f <| box a

  instance instMvQPF : MvQPF (Arrow' x) where
    P           := ArrowPFunctor x
    abs         := @unbox x
    repr        := @box x
    abs_repr    := unbox_box_id
    abs_map     := by intros; rfl

  /--
    `Arrow`, for a domain `x` that lives in a smaller universe than the functor.
    Not reducible, so that the instances of `Arrow` and `LiftArrow` do not overlap
  -/
  def LiftArrow.{v, w} (x : Type v) : CurriedTypeFun.{max v w, max v w} 1
    := (x → ·)

  instance : MvFunctor (TypeFun.ofCurried (LiftArrow.{v, w} x)) where
    map f a     := fun i => f .fz (a i)

  /-- The domain is `ULift`ed in the polynomial functor only -/
  instance : MvQPF (TypeFun.ofCurried (LiftArrow.{v, w} x)) :=
    quotientQPF (F := Arrow' (ULift.{w} x))
      (FG_abs := fun a i => a ⟨i⟩) (FG_repr := fun a i => a i.down)
      (fun _ => rfl) (fun _ _ => rfl)

end Arrow

export Arrow (QpfArrow QpfArrow' Arrow Arrow')

end MvQPF
