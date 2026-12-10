import Qpf.Macro.Data.Replace
import Qpf.Macro.Data.RecForm
import Qpf.Macro.Data.View

open Lean Meta Elab Elab.Command
open PrettyPrinter (delab)

open Macro (withQPFTraceNode elabCommandAndTrace)

namespace Data.Command
open Parser in
/--
  Count the number of arguments to a constructor
-/
partial def countConstructorArgs : Syntax → Nat
  | Syntax.node _ ``Term.arrow #[_, _, tail]  => 1 + (countConstructorArgs tail)
  | _                                         => 0

/--
  Add definitions for constructors
  that are generic across two input types shape and name.
  Additionally we allow the user to control how names are generated.
  Any binders passed in `binders` are added as parameters to the generated constructor
-/
def mkConstructorsWithNameAndType
    (view : DataView) (shape : Name)
    (nameGen : CtorView → Name) (argTy retTy : Term)
    (binders : TSyntaxArray ``Parser.Term.bracketedBinder := #[])
    : CommandElabM Unit := do
  for (ctor, dep) in view.ctors.zip view.depBinders do
    withQPFTraceNode "define constructor {ctor.declName}" <| do
    trace[QPF] "type := {ctor.type?}"
    let n_args := (ctor.type?.map countConstructorArgs).getD 0

    let args := (← (List.range n_args).mapM
      fun _ => do pure <| mkIdent <|← Elab.Term.mkFreshBinderName).toArray

    let pointConstructor := mkIdent ((DataCommand.fixOrCofix view.command).getId ++ `mk)
    let shapeCtor := mkIdent <| Name.replacePrefix ctor.declName view.declName shape
    trace[QPF] "shapeCtor = {shapeCtor}"

    let argTypes := RecursionForm.extract ctor view.getExpectedType
      |>.map (RecursionForm.replaceRec view.getExpectedType argTy)

    let (body, type) ← if dep.isEmpty then
        let body ← if n_args = 0 then
            `($pointConstructor $shapeCtor)
          else
            `(fun $args:ident* => $pointConstructor ($shapeCtor $args:ident*))
        pure (body, ← RecursionForm.toType retTy argTypes)
      else
        -- The last argument of the shape constructor is the tuple of the dependent binders
        let args := args.pop
        let depArgs ← dep.mapM fun _ => mkIdent <$> Elab.Term.mkFreshBinderName
        let body ← `(@fun $args:ident* $depArgs:ident* =>
          $pointConstructor ($shapeCtor $args:ident* ⟨$depArgs,*⟩))
        let retTy ← dep.foldrM (init := retTy) fun b acc =>
          let ty : Term := ⟨Replace.replaceAllStx view.getExpectedType argTy b.type⟩
          if b.bi.isImplicit then `({$(⟨b.id⟩) : $ty} → $acc) else `(($(⟨b.id⟩) : $ty) → $acc)
        pure (body, ← RecursionForm.toType retTy argTypes.dropLast)

    let modifiers : Modifiers := {
      computeKind := view.modifiers.computeKind
      attrs := #[{
        name := `matchPattern
      }]
    }
    let declId := mkIdent $ nameGen ctor

    elabCommandAndTrace <|← `(
      $(quote modifiers):declModifiers
      def $declId:ident $binders*: $type := $body:term
    )

  return

/--
  Add convenient constructor functions to the environment
-/
def mkConstructors (view : DataView) (shape : Name) : CommandElabM Unit :=
  withQPFTraceNode "deriving constructors" (tag := "mkConstructors") <| do

  let explicit ← view.getExplicitExpectedType
  let nameGen := (·.declName.replacePrefix (←getCurrNamespace) .anonymous)

  mkConstructorsWithNameAndType view shape nameGen explicit explicit

end Data.Command
