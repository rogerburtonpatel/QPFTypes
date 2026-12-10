import Mathlib.Data.QPF.Multivariate.Constructions.Fix

/-!
# The computation rule of `MvQPF.Fix.drec`

Mathlib defines the dependent recursor `Fix.drec`, on which `data` builds `rec` and `casesType`,
without the equation that says what it does on `Fix.mk`. `Fix.drec_mk` is that equation.
-/

namespace MvQPF
open MvFunctor TypeVec

universe u
variable {n : ℕ} {F : TypeVec.{u} (n + 1) → Type u} [q : MvQPF F] {α : TypeVec.{u} n}
  {β : Fix F α → Type u}
  (g : ∀ x : F (α ::: _root_.Sigma β), β (Fix.mk <| (id ::: Sigma.fst) <$$> x))

/-- The recursion that `Fix.drec` is defined by returns its argument as first component.
    This is the proof inside the definition of `Fix.drec` -/
theorem Fix.rec_sigma_fst (x : Fix F α) :
    (Fix.rec (fun i => (⟨_, g i⟩ : _root_.Sigma β)) x).1 = x := by
  apply Fix.ind_rec _ id _ x
  intro x' ih
  rw [Fix.rec_eq]
  dsimp
  simp only [appendFun_id_id, MvFunctor.id_map] at ih
  congr
  conv =>
    rhs
    rw [← ih]
  rw [MvFunctor.map_map, ← appendFun_comp, id_comp]
  simp only [Function.comp_def]

/-- The recursion that `Fix.drec` is defined by pairs its argument with the result of `Fix.drec` -/
theorem Fix.rec_sigma_eq (x : Fix F α) :
    Fix.rec (fun i => (⟨_, g i⟩ : _root_.Sigma β)) x = ⟨x, Fix.drec g x⟩ :=
  Sigma.ext (Fix.rec_sigma_fst g x) (cast_heq _ _).symm

/-- The computation rule of `Fix.drec`: on `Fix.mk x`, apply `g` to `x`, with every recursive
    occurrence `y` paired with `Fix.drec g y`.
    The two sides have types that are equal, but not by definition -/
theorem Fix.drec_mk (x : F (α ::: Fix F α)) :
    HEq (Fix.drec g (Fix.mk x))
      (g ((id ::: fun y => (⟨y, Fix.drec g y⟩ : _root_.Sigma β)) <$$> x)) := by
  have h := Fix.rec_eq (fun i => (⟨_, g i⟩ : _root_.Sigma β)) x
  rw [funext (Fix.rec_sigma_eq g)] at h
  exact (Sigma.mk.inj_iff.mp h).2

end MvQPF
