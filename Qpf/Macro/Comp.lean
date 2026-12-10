/-
  This file establishes a `qpf` macro that can be used to define QPFs in an equational way.

  It supports simple projections, as in
  `qpf F₁ α β γ := γ`

  We can leave out the names for unused variables
  `qpf F₂ α _ _ := α`

  We can define constant functors, that don't depend on their variables at all
  `qpf F_int α β := Int`

  It's primary use is for (nested) compositions
  `qpf F₃ α β := F₁ β α (F_int β α)`


  Note that the macro just compiles these equations into the appropriate constructions on QPFs.
-/

import Mathlib.Data.QPF.Multivariate.Constructions.Comp
import Mathlib.Data.QPF.Multivariate.Constructions.Const
import Mathlib.Data.QPF.Multivariate.Constructions.Prj
import Mathlib.Data.QPF.Multivariate.Constructions.Sigma
import Mathlib.Data.Vector.Basic

import Qpf.Qpf
import Qpf.Qpf.Multivariate.Basic
import Qpf.Macro.Common

import Qq

namespace Macro.Comp
open MvQPF
open Lean Elab Term Command Meta

open PrettyPrinter (delab)
open Syntax
open Parser.Term (bracketedBinder)
open Parser.Command (declModifiers definition)

open Macro (withQPFTraceNode)

open Qq

-- TODO: make everything work without this compatibility coercion
open TSyntax.Compat

def synthMvFunctor {n : Nat} (F : Q(TypeFun.{u,u} $n)) : MetaM Q(MvFunctor $F) := do
  let inst_type : Q(Type (u+1)) :=
    q(MvFunctor $F)
  synthInstanceQ inst_type

def synthQPF {n : Nat} (F : Q(TypeFun.{u,u} $n)) : MetaM Q(MvQPF $F) := do
  let inst_type : Q(Type (u+1)) :=
    q(MvQPF $F)
  synthInstanceQ inst_type



/--
  Given an expression `e`, tries to find the largest subexpression `F` such that
    * `e = F α₀ ... αₙ`, for some list of arguments `α_i`, and
    * `F` contains no live variables, and
    * `F` is a QPF
  Then, tries to infer an instance of `MvQPF (TypeFun.curried F)`
-/
protected partial def parseApp (isLiveVar : FVarId → Bool) (F : Q(Type u)) :
    TermElabM ((n : Nat) × Q(TypeFun.{u,u} $n) × List.Vector Expr n) :=
  if F.isApp then
    /-
      HACK: Technically `F` is *not* an instance of `CurriedTypeFun 0`.
      However, we know that it is an application, and we only check the type after
      deconstructing the application
    -/
    parseAppAux F ⟨[], rfl⟩ none
  else
    throwError "application expected:\n {F}"

where
  parseAppAux : {n : Nat} → Q(CurriedTypeFun.{u,u} $n) → List.Vector Expr n → Option Exception → _
  | depth', Expr.app F a, args', _ => do
    let args := .cons a args'
    let depth : Nat := depth' + 1
    let F : Q(CurriedTypeFun.{u,u} $depth) := F

    trace[QPF] "F := {F}\nargs := {args.toList}\ndepth := {depth}"
    F.check
    try
      -- Only try to infer QPF if `F` contains no live variables
      if !F.hasAnyFVar isLiveVar then
        let F : Q(TypeFun.{u,u} $depth) :=
          q(TypeFun.ofCurried $F)
        let _ ← synthQPF F
        return ⟨depth, F, args⟩
      throwError "Smallest function subexpression still contains live variables:\n  {F}\ntry marking more variables as dead"
    catch e =>
      @parseAppAux depth F args (some e)

  | depth, F, args, e  => do
    if F.hasAnyFVar isLiveVar then
      match e with
      | some e => throw e
      | none =>
        throwError "Smallest function subexpression still contains live variables:\n  {F}\ntry marking more variables as dead"
    else
      trace[QPF] "F := {F}\nargs := {args.toList}\ndepth := {depth}"
      let F : Q(TypeFun.{u,u} $depth)
        := q(TypeFun.ofCurried $F)
      let _ ← synthQPF F
      return ⟨depth, F, args⟩




def List.indexOf' {α : Type} [BEq α] :  α → (as : List α) → Option (Fin2 (as.length))
  | _, []       =>  none
  | a, b :: bs  =>  if a == b then
                      some .fz
                    else
                      match indexOf' a bs with
                      | none   => none
                      | some i => some <| .fs i


def Fin2.toExpr {n : Nat} : Fin2 n → Q(Fin2 $n)
  | .fz   => q(Fin2.fz)
  | .fs i => q(Fin2.fs $(toExpr i))

instance {n : Nat} : ToExpr (Fin2 n) where
  toExpr      := Fin2.toExpr
  toTypeExpr  := q(Fin2 $n)


def Vec.toExpr {α : Q(Type u)} : {n : Nat} → Vec Q($α) n → Q(Vec $α $n)
  | 0,   _  => q(Vec.nil)
  | _+1, as =>
    let a : Q($α) := as.last
    let as := toExpr as.drop
    q(Vec.append1 $as $a)

instance {α : Q(Type u)} {n : Nat} : ToExpr (Vec Q($α) n) where
  toExpr      := Vec.toExpr
  toTypeExpr  := q(Vec $α $n)

def DVec.toExpr {n : Nat} {αs : Q(Fin2 $n → Type u)} (xs : DVec (fun (i : Fin2 n) => Q($αs $i))) :
    Q(DVec.{u} $αs) :=
  match n with
  | 0   => q(Fin2.elim0)
  | _+1 =>
    let a : Q($αs 0) := xs.last
    let as := toExpr xs.drop
    q(fun
      | .fz   => $a
      | .fs i => $as i
    )

/-! ## instances
Our automation needs to refer to instances of `MvQPF` by name.
Since the name of those instances might change, we define our own aliasses
to guard against this.
-/
@[instance_reducible]
protected def instMvQPFComp (F : TypeFun n) (Gs : Fin2 n → TypeFun m)
    [q : MvQPF F] [qG : ∀ i, MvQPF (Gs i)] :
    MvQPF (Comp F Gs) :=
  inferInstance

@[instance_reducible]
protected def instMvQPFSigma {A : Type u} (F : A → TypeFun.{u,u} n) [q : ∀ a, MvQPF (F a)] :
    MvQPF (MvQPF.Sigma F) :=
  inferInstance

@[instance_reducible]
protected def instMvQPFPi {A : Type u} (F : A → TypeFun.{u,u} n) [q : ∀ a, MvQPF (F a)] :
    MvQPF (MvQPF.Pi F) :=
  inferInstance

structure ElabQpfResult (u : Level) (arity : Nat) where
  F : Q(TypeFun.{u,u} $arity)
  qpf     : Q(@MvQPF _ $F) := by exact q(by infer_instance)

def isLiveVar (varIds : List.Vector FVarId n) (id : FVarId) := varIds.toList.contains id

/-- The universe `v` of `A : Type v`, or `none` if `v` could be unified with `u` -/
def liftedFrom? (u : Level) (A : Expr) : MetaM (Option Level) := do
  let v ← instantiateLevelMVars (← getDecLevel A)
  if ← checkpointDefEq (mayPostpone := false) (isLevelDefEq v u) then
    return none
  -- Lean gives up on `max ?n 1 =?= 1`, which holds for `?n := 1`
  let u ← instantiateLevelMVars u
  if !v.hasMVar && (u.replace fun | .mvar _ => some v | _ => none).isEquiv v then
    (collectLevelMVars {} (.sort u)).result.forM (assignLevelMVar · v)
    return none
  return some v

open PrettyPrinter in
mutual
partial def handleLiveFVar (vars : List.Vector FVarId arity) (target : FVarId)  : TermElabM (ElabQpfResult u arity) := do
  trace[QPF] f!"target {Expr.fvar target} is a free variable"
  let ind ← match List.indexOf' target vars.toList with
  | none      => throwError "Free variable {Expr.fvar target} is not one of the qpf arguments"
  | some ind  => pure ind

  let ind : Fin2 arity := cast (by simp) ind.inv
  let prj := q(@Prj.{u} $arity $ind)
  trace[QPF] "represented by: {prj}"

  pure { F := prj, qpf := q(Prj.mvqpf _) }

partial def handleConst (target : Q(Type u))  : TermElabM (ElabQpfResult u arity) := do
  trace[QPF] "target {target} is a constant"
  let const := q(Const.{u} $arity $target)
  trace[QPF] "represented by: {const}"
  pure { F := const, qpf := q(Const.mvqpf)}


partial def handleApp (vars : List.Vector FVarId arity) (target : Q(Type u)) : TermElabM (ElabQpfResult u arity) := do
  let vars' := vars.toList

  let ⟨numArgs, F, args⟩ ← (Comp.parseApp (isLiveVar vars) target)
  trace[QPF] "target {target} is an application of {F} to {args.toList}"

  /-
    Optimization: check if the application is of the form `F α β γ .. = G α β γ ..`.
    In such cases, we can directly return `G`, rather than generate a composition of projections.
  -/

  let is_trivial := args.toList.mapM Expr.fvarId? == some vars'

  if is_trivial then
    trace[QPF] "The application is trivial"
    let qpf ← synthInstanceQ q(MvQPF $F)
    return { F, qpf }
  else
    let G ← args.mmap (elabQpf vars · none false)

    let Fqpf ← synthInstanceQ q(@MvQPF _ $F)

    let G : Vec _ numArgs := fun i => G.get i.inv
    let GExpr : Q(Vec (TypeFun.{u,u} $arity) $numArgs) :=
      Vec.toExpr (fun i => (G i).F)
    let GQpf : Q(∀ i, MvQPF.{u,u} ($GExpr i)) :=
      let αs := q(fun i => MvQPF.{u,u} ($GExpr i))
      @DVec.toExpr _ _ αs (fun i => (G i).qpf)

    let comp := q(@Comp $numArgs _ $F $GExpr)
    trace[QPF] "G := {GExpr}"
    trace[QPF] "comp := {comp}"

    let qpf := q(
      @Macro.Comp.instMvQPFComp (q := $Fqpf) (qG := $GQpf)
    )
    return { F := comp, qpf }


partial def handleArrow (binderType body : Expr) (vars : List.Vector FVarId arity) (targetStx : Option Term := none) (normalized := false) : TermElabM (ElabQpfResult u arity) := do
  -- `mkAppM` would run at a new metavariable depth, where it may not assign `u`
  let arrow := match ← liftedFrom? u binderType with
    | none   => .const ``MvQPF.Arrow.Arrow [u]
    | some v => .const ``MvQPF.Arrow.LiftArrow [v, u]
  let newTarget := mkApp2 arrow binderType body
  Meta.check newTarget
  elabQpf vars newTarget targetStx normalized

/-- `Σ a : A, β a` (or `∀ a : A, β a`, if `pi`) is a QPF if `A` is dead, and `β a` is a QPF for every `a` -/
partial def handleDep (pi : Bool) (A β : Expr) (vars : List.Vector FVarId arity) : TermElabM (ElabQpfResult u arity) := do
  if A.hasAnyFVar (isLiveVar vars) then
    throwError "The type of a variable that a constructor argument depends on may not contain live variables:\n  {A}"
  let (F, qpf) ← withLocalDeclD (if β.isLambda then β.bindingName! else `a) A fun a => do
    let res : ElabQpfResult u arity ← elabQpf vars (β.beta #[a])
    return (← mkLambdaFVars #[a] res.F, ← mkLambdaFVars #[a] res.qpf)
  let n := toExpr arity
  let (F, qpf) := match ← liftedFrom? u A, pi with
    | none,   false => (mkApp3 (.const ``MvQPF.Sigma [u]) n A F,
                        mkApp4 (.const ``Macro.Comp.instMvQPFSigma [u]) n A F qpf)
    | none,   true  => (mkApp3 (.const ``MvQPF.Pi [u]) n A F,
                        mkApp4 (.const ``Macro.Comp.instMvQPFPi [u]) n A F qpf)
    | some v, false => (mkApp3 (.const ``MvQPF.LiftSigma [v, u]) n A F,
                        mkApp4 (.const ``MvQPF.LiftSigma.instMvQPF [v, u]) n A F qpf)
    | some v, true  => (mkApp3 (.const ``MvQPF.LiftPi [v, u]) n A F,
                        mkApp4 (.const ``MvQPF.LiftPi.instMvQPF [v, u]) n A F qpf)
  Meta.check qpf
  return { F, qpf }

/--
  Elaborate the body of a qpf
-/
partial def elabQpf {arity : Nat} (vars : List.Vector FVarId arity) (target : Q(Type u)) (targetStx : Option Term := none) (normalized := false) :
    TermElabM (ElabQpfResult u arity) := do
  trace[QPF] "elabQPF :: {(vars.map Expr.fvar).toList} -> {target}"
  let isLiveVar := isLiveVar vars

  if let some target := target.fvarId?.filter isLiveVar then
    handleLiveFVar vars target
  else if !target.hasAnyFVar isLiveVar then
    handleConst target
  else if target.isAppOfArity ``_root_.Sigma 2 then
    handleDep false target.appFn!.appArg! target.appArg! vars
  else if target.isApp then -- Could be pattern-matched here as well
    handleApp vars target
  else if let .forallE name binderType body bi := target then
    if body.hasLooseBVars then
      handleDep true binderType (.lam name binderType body bi) vars
    else
      handleArrow binderType body vars (normalized := normalized) (targetStx := targetStx)
  else if !normalized then
    let target ← whnfR target
    elabQpf vars target targetStx true
  else
    let extra := if target.isForall then "Dependent arrows / forall are not supported" else ""
    throwError f!"Unexpected target expression :\n {target}\n{extra}\nNote that the expression contains live variables, hence, must be functorial"
end

structure QpfCompositionBodyView where
  (type?  : Option Syntax := none)
  (target : Term)
  (liveBinders deadBinders : Array Syntax)



structure QpfCompositionBinders where
  (liveBinders deadBinders : Array Syntax)

/--
  Given the description of a QPF composition (`QpfCompositionView`), generate the syntax for a term
  that represents the desired functor (in uncurried form)
-/
def elabQpfCompositionBody (view: QpfCompositionBodyView) :
      CommandElabM (Term × Term) := do
  withQPFTraceNode "composition pipeline"
    (tag := "elabQpfCompositionBody") <| do

  withQPFTraceNode "arguments" <| do
    trace[QPF] "type?       := {view.type?}"
    trace[QPF] "target      := {view.target}"
    trace[QPF] "liveBinders := {view.liveBinders}"
    trace[QPF] "deadBinders := {view.deadBinders}"

  runTermElabM fun _ => do
    let u : Level ←
      if let some typeStx := view.type? then
        let type ← elabTerm typeStx (some <| .sort <|<- mkFreshLevelMVar)
        let type ← whnf type
        match type with
          | .sort (.succ u) => pure u
          | _ => throwErrorAt typeStx "invalid qpf, resulting type must be a type (e.g., `Type`, `Type _`, or `Type u`)"
      else
        mkFreshLevelMVar

    withAutoBoundImplicit <|
    elabBinders view.deadBinders fun _deadVars =>
    withLiveBinders view.liveBinders fun vars =>
    withoutAutoBoundImplicit <| do
      -- An error in the target is the only one worth reporting: everything below depends on it
      let target_expr ← withoutErrToSorry do
        let target ← elabTermEnsuringTypeQ (u:=u.succ.succ) view.target q(Type u)
        synthesizeSyntheticMVarsNoPostponing
        pure target
      -- Live variables may hide in the assignment of a metavariable, e.g., of an implicit argument
      let target_expr : Q(Type u) ← instantiateMVars target_expr
      let arity := vars.toList.length
      let vars : List.Vector _ arity := ⟨vars.toList, rfl⟩

      let some vars := vars.mmap Expr.fvarId? |
        throwError "Expected all args to be fvars" -- TODO: throwErrorAt

      let res ← elabQpf vars target_expr view.target

      res.F.check
      res.qpf.check

      -- The second universe of a lifted construction cannot be inferred from its arguments, so
      -- print all universes, after assigning the smallest universe to those that are still free
      let lifted := ((← instantiateMVars res.F).find? fun e =>
        e.isConstOf ``MvQPF.LiftSigma || e.isConstOf ``MvQPF.LiftPi
          || e.isConstOf ``MvQPF.Arrow.LiftArrow).isSome
      if lifted then
        (collectLevelMVars {} (← instantiateMVars res.F)).result.forM (assignLevelMVar · .zero)
      -- `F` and `qpf` are elaborated again, so they are printed in full, without any `⋯`.
      -- `delab` stores the position of a subterm as a source position, which is not a position
      -- in the file: an error at such a position takes forever to report
      let noPos (stx : Term) : Term := ⟨stx.raw.rewriteBottomUp (·.setInfo .none)⟩
      let (F, qpf) ← withOptions (fun opt => opt.insert `pp.explicit true
          |>.insert `pp.universes lifted
          |>.insert `pp.proofs true
          |>.insert `pp.deepTerms true
          |>.insert `pp.maxSteps (.ofNat 1000000000)) <| do
        let F ← delab res.F
        let qpf ← delab res.qpf
        pure (noPos F, noPos qpf)

      withQPFTraceNode "results …" <| do
        trace[QPF] "Functor (expr) := {res.F}"
        trace[QPF] "Functor (stx)  := {F}"
        trace[QPF] "MvQPF   (expr) := {res.qpf}"
        trace[QPF] "MvQPF   (stx)  := {qpf}"
      return ⟨F, qpf⟩


structure QpfCompositionView where
  (modifiers  : Modifiers := {})
  (F          : Name)                        -- Name of the functor to be defined
  (binders    : Syntax)
  (type?      : Option Term := none)
  (target     : Term)


/--
  Given the description of a QPF composition (`QpfCompositionView`), add a declaration for the
  desired functor (in both curried form as the `F` and uncurried form as `F.typefun`)
-/
def elabQpfComposition (view: QpfCompositionView) : CommandElabM Unit := do
  let (liveBinders, deadBinders) ← splitLiveAndDeadBinders view.binders.getArgs
  let (deadBindersNoHoles, deadBinderNames) ← mkFreshNamesForBinderHoles deadBinders


  /-
    Elaborate body
  -/
  let ⟨body, qpf⟩ ← elabQpfCompositionBody {
    type?   := view.type?
    target  := view.target
    liveBinders,
    deadBinders,
  }

  /-
    Define the qpf using the elaborated body
  -/
  let F_internal := mkIdent $ Name.mkStr view.F "Uncurried";
  let F := mkIdent view.F;
  let modifiers := quote (k := ``declModifiers) view.modifiers;

  let live_arity := mkNumLit liveBinders.size.repr;
  trace[QPF] "body: {body}"
  elabCommand <|← `(
      $modifiers:declModifiers
      def $F_internal:ident $deadBinders:bracketedBinder* :
        TypeFun $live_arity :=
      $body:term
  )

  let deadBinderNamedArgs ← deadBinderNames.mapM fun n => `(Parser.Term.namedArgument| ($n:ident := $n:term))
  let F_internal_applied ← `($F_internal $deadBinderNamedArgs:namedArgument*)


  let cmd ← `(
      $modifiers:declModifiers
      def $F:ident $deadBinders:bracketedBinder* : CurriedTypeFun $live_arity :=
        TypeFun.curried $F_internal_applied

      $modifiers:declModifiers
      instance $deadBinders:bracketedBinder* : MvQPF ($F_internal_applied) := $qpf:term
  )
  trace[QPF] "cmd: {cmd}"
  elabCommand cmd


  let F_applied ← `($F $deadBinderNamedArgs:namedArgument*)

  let cmd ← `(
    $modifiers:declModifiers
    instance $deadBindersNoHoles:bracketedBinder* : MvQPF (TypeFun.ofCurried $F_applied) :=
      MvQPF.instQPF_ofCurried_curried
  )
  trace[QPF] "cmd₂: {cmd}"
  elabCommand cmd



elab "qpf " F:ident sig:optDeclSig " := " target:term : command => do
  let type? := sig.raw[1]!
                  |>.getOptional?
                  |>.map fun sigInner =>
                            TSyntax.mk sigInner[1]!
  elabQpfComposition ⟨{}, F.getId, sig.raw[0]!, type?, target⟩




end Macro.Comp
