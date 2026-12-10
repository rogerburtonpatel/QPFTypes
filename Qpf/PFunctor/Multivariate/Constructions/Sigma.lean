import Mathlib.Data.QPF.Multivariate.Constructions.Sigma
import Mathlib.Data.QPF.Multivariate.Constructions.Quot

namespace MvQPF
open MvFunctor

universe v w
variable {n : ℕ} {A : Type v} (F : A → TypeVec.{max v w} n → Type (max v w))

/-- `MvQPF.Sigma`, for an index type `A` that lives in a smaller universe than the functors -/
def LiftSigma (α : TypeVec.{max v w} n) : Type (max v w) :=
  Σ a : A, F a α

/-- `MvQPF.Pi`, for an index type `A` that lives in a smaller universe than the functors -/
def LiftPi (α : TypeVec.{max v w} n) : Type (max v w) :=
  ∀ a : A, F a α

namespace LiftSigma

instance [∀ a, MvFunctor (F a)] : MvFunctor (LiftSigma F) where
  map f x := ⟨x.1, f <$$> x.2⟩

/-- The index type is `ULift`ed in the polynomial functor only -/
instance instMvQPF [∀ a, MvQPF (F a)] : MvQPF (LiftSigma F) :=
  quotientQPF (F := Sigma fun a : ULift.{w} A => F a.down)
    (FG_abs := fun x => ⟨x.1.down, x.2⟩) (FG_repr := fun x => ⟨⟨x.1⟩, x.2⟩)
    (fun _ => rfl) (fun _ _ => rfl)

end LiftSigma

namespace LiftPi

instance [∀ a, MvFunctor (F a)] : MvFunctor (LiftPi F) where
  map f x := fun a => f <$$> x a

/-- The index type is `ULift`ed in the polynomial functor only -/
instance instMvQPF [∀ a, MvQPF (F a)] : MvQPF (LiftPi F) :=
  quotientQPF (F := Pi fun a : ULift.{w} A => F a.down)
    (FG_abs := fun x a => x ⟨a⟩) (FG_repr := fun x a => x a.down)
    (fun _ => rfl) (fun _ _ => rfl)

end LiftPi
end MvQPF
