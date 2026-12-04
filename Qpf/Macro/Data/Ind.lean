import Qpf.Macro.Data.RecForm
import Qpf.Macro.Data.View
import Qpf.Macro.Common
import Mathlib.Data.QPF.Multivariate.Constructions.Fix
import Mathlib.Tactic.ExtractGoal

open Lean.Parser (Parser)
open Lean Meta Elab.Command Elab.Term Parser.Term
open Lean.Parser.Tactic (inductionAlt)

open Macro (withQPFTraceNode elabCommandAndTrace)

def flattenForArg (n : Name) := Name.str .anonymous $ n.toStringWithSep "_" true

/-- Both `bracketedBinder` and `matchAlts` have optional arguments,
which cause them to not by recognized as parsers in quotation syntax
(that is, ``` `(bracketedBinder| ...) ``` does not work).
To work around this, we define aliases that force the optional argument to it's default value,
so that we can write ``` `(bb| ...) ```instead. -/
abbrev bb            : Parser := bracketedBinder
abbrev matchAltExprs : Parser := matchAlts

/- Since `bb` and `matchAltExprs` are aliases for `bracketedBinder`, resp. `matchAlts`,
we can safely coerce syntax of these categories  -/
instance : Coe (TSyntax ``bb) (TSyntax ``bracketedBinder)      where coe x := ⟨x.raw⟩
instance : Coe (TSyntax ``matchAltExprs) (TSyntax ``matchAlts) where coe x := ⟨x.raw⟩

section
variable {m} [Monad m] [MonadQuotation m] [MonadError m] [MonadTrace m] [AddMessageContext m]

/-- An argument of a constructor, as the recursors see it -/
structure RecField where
  id        : Ident
  type      : Term
  bi        : BinderInfo
  /-- The argument of the shape's constructor that holds the field -/
  arg       : Nat
  /-- The position of the field in that argument, a right-nested tuple with `size` components -/
  pos       : Nat
  size      : Nat
  /-- The arguments `xs` for which `id xs` is a recursive occurrence, if there is one:
      `#[]` for the recursive type itself, `#[x]` for a function `(x : A) → T` into it -/
  recArgs?  : Option (Array Ident)

/-- The value of the field, where `args` are the arguments of the shape's constructor -/
def RecField.sel (f : RecField) (args : Array Ident) : m Term := do
  let mut val : Term := args[f.arg]!
  for _ in [0:f.pos] do
    val ← `(($val).2)
  if f.pos + 1 < f.size then `(($val).1) else pure val

/-- Apply `body` to the recursive occurrence in a field with value `val`, under a `∀` (if `pi`)
    or a `fun` that binds the arguments of that occurrence. Other fields are returned as they are -/
def RecField.occ (f : RecField) (val : Term) (pi : Bool) (body : Term → m Term) : m Term := do
  let some xs := f.recArgs? | return val
  let body ← body (Syntax.mkApp val xs)
  if xs.isEmpty then pure body
  else if pi then `(∀ $xs*, $body) else `(fun $xs* => $body)

/-- The constructor `name` of `type`, applied to its fields -/
def mkCtorApp (type name : Name) (fields : Array RecField) : m Term := do
  -- Implicit fields are passed by name
  let named ← (fields.filter (!·.bi.isExplicit)).mapM fun f =>
    `(namedArgument| ($f.id:ident := $f.id:term))
  let args := (fields.filter (·.bi.isExplicit)).map (·.id)
  -- The full name: a field with the name of the constructor shadows the short one
  return Syntax.mkApp (mkCIdent (type ++ name)) (named.map (⟨·.raw⟩ : _ → Term) ++ args)

/-- Generate the binders for the different recursors -/
def mkRecursorBinder
    (type name : Name)
    (fields : Array RecField)
    (inclMotives : Bool)
    (id : Ident := mkIdent (flattenForArg name)) : m (TSyntax ``bracketedBinder) := do
  let out ← `(motive $(← mkCtorApp type name fields))
  let out ←
    if inclMotives then
      (fields.filter (·.recArgs?.isSome)).foldrM (init := out) fun f acc => do
        `($(← f.occ f.id true fun t => `(motive $t)) → $acc)
    else pure out

  let ty ← fields.foldrM (init := out) fun f acc =>
    if f.bi.isExplicit then `(($f.id : $f.type) → $acc) else `({$f.id : $f.type} → $acc)

  `(bb | ($id : $ty))

def toEqLenNames     (x : Array α) : m $ Array Ident := x.mapM (fun _ => mkIdent <$> mkFreshBinderName)

/-- Fresh names for the arguments of the shape's constructor; the last field is in the last one -/
def shapeArgs (fields : Array RecField) : m $ Array Ident :=
  toEqLenNames <| Array.range <| (fields.back?.map (·.arg + 1)).getD 0

/-- If the array is a singleton then this can be yielded by the proof,
otherwise it will be a n-ary product  -/
def wrapIfNotSingle (arr : TSyntaxArray `term) : m Term :=
  if let #[s] := arr then `($s)
  else `(⟨$arr,*⟩)

/-- This function behaves like reduce but is specialized for TSyntaxes.
It is used to insert ∧s between entries -/
def seq (f : TSyntax kx → TSyntax kx → m (TSyntax kx)) : List (TSyntax kx) → m (TSyntax kx)
  | [hd] => pure hd
  | hd :: tl => do f hd (← seq f tl)
  | [] => throwError "Expected at least one value for interspersing"

def generateIndBody (ctors : Array (Name × Array RecField)) (includeMotive : Bool) : m $ TSyntax ``matchAlts := do
  let deeper: (TSyntaxArray ``matchAlt) ← ctors.mapM fun ⟨outerCase, fields⟩ => do
    let callName := mkIdent $ flattenForArg outerCase
    let outerCaseId := mkIdent $ `Shape ++ outerCase
    let recs := fields.filter (·.recArgs?.isSome)

    let names ← shapeArgs fields
    let vals ← fields.mapM (·.sel names)

    if recs.isEmpty || !includeMotive then
      return ← `(matchAltExpr| | $outerCaseId $names*, ih => (@$callName $vals*))

    -- The witness has the arguments of the shape's constructor,
    -- with every recursive occurrence in a subtype of `motive`
    let ws ← toEqLenNames names

    let cases: TSyntaxArray _ ← ctors.mapM fun ⟨innerCase, _⟩ => do
      let innerCaseTag := mkIdent innerCase
      if innerCase != outerCase then
        `(inductionAlt| | $innerCaseTag:ident => contradiction)
      else
        let proofs ← recs.mapM fun f => do
          f.occ (← f.sel ws) false fun t => `(($t).property)
        let injections ← toEqLenNames names

        `(inductionAlt| | $innerCaseTag:ident $[$ws:ident]* => (
            injection proof with $injections*
            subst $injections:ident*
            exact $(← wrapIfNotSingle proofs)
        ))

    let witnesses ← toEqLenNames recs
    let proofs ← wrapIfNotSingle witnesses
    let type ← seq (fun a b => `($a ∧ $b))
      (← recs.mapM fun f => do f.occ (← f.sel names) true fun t => `(motive $t)).toList

    `(matchAltExpr|
      | $outerCaseId $names*, ih =>
        have $proofs:term : $type := by
          simp only [
            $(mkIdent ``MvFunctor.LiftP):ident,
            $(mkIdent ``TypeVec.PredLast):ident
          ] at ih

          rcases ih with ⟨w, proof⟩
          cases w with
          $cases:inductionAlt*
        @$callName $vals* $witnesses*
    )

  `(matchAltExprs| $deeper:matchAlt* )

def generateRecBody (ctors : Array (Name × Array RecField)) (includeMotive : Bool) : m $ TSyntax ``matchAlts := do
  let deeper: (TSyntaxArray ``matchAlt) ← ctors.mapM fun ⟨outerCase, fields⟩ => do
    let callName := mkIdent $ flattenForArg outerCase
    let outerCaseId := mkIdent $ `Shape ++ outerCase

    let names ← shapeArgs fields

    -- A recursive occurrence is paired with the result of the recursion on it
    let vals ← fields.mapM fun f => do
      f.occ (← f.sel names) false fun t => `(($t).1)
    let motiveArgs ← if includeMotive then
        (fields.filter (·.recArgs?.isSome)).mapM fun f => do
          f.occ (← f.sel names) false fun t => `(($t).2)
      else pure #[]

    `(matchAltExpr|
      | $outerCaseId $names* =>
        @$callName $vals* $motiveArgs*
    )

  `(matchAltExprs| $deeper:matchAlt*)

/-- `type`, without enclosing parentheses -/
partial def stripParens : Term → Term
  | `(($type)) => stripParens type
  | type => type

/-- The fields of a constructor: the arguments of the shape's constructor, where the dependent
    binders `dep` take the place of the last argument, into which `preProcessCtors` packed them -/
def recFields (rec_type : Term) (ctor : CtorView) (dep : Array BinderView) :
    CommandElabM (Array RecField) := do
  let occurs (stx : Syntax) := (stx.find? (· == rec_type)).isSome
  let fresh (id : Syntax) : CommandElabM Ident :=
    if id.isIdent then pure ⟨id⟩ else mkIdent <$> mkFreshBinderName
  let mkField (id type : Syntax) (bi : BinderInfo) (arg pos size : Nat) : CommandElabM RecField := do
    let recArgs? ← if !occurs type then pure none else
      let (xs, res) ← binderViewsOfType (stripParens ⟨type⟩)
      if stripParens ⟨res⟩ != rec_type || xs.any (fun x => !x.bi.isExplicit || occurs x.type) then
        throwErrorAt type "Cannot handle recursive forms"
      some <$> (xs.flatMap (·.id.getArgs)).mapM fresh
    return { id := ← fresh id, type := ⟨type⟩, bi, arg, pos, size, recArgs? }

  let argTypes := (ctor.type?.map (RecursionForm.getArgTypes ⟨·⟩)).getD [] |>.dropLast |>.toArray
  let plain := if dep.isEmpty then argTypes else argTypes.pop
  let plain ← plain.zipIdx.mapM fun (type, i) => mkField .missing type .default i 0 1
  let dep ← dep.zipIdx.mapM fun (b, i) => mkField b.id b.type b.bi plain.size i dep.size
  return plain ++ dep

/-- The computation rules of `rec`: for every constructor `c`, the theorem `rec_c` says that
    `rec` on `c` is the minor premise of `c`, applied to the arguments of `c` and to `rec` of
    its recursive arguments. They hold by `MvQPF.Fix.drec_mk` -/
def genRecEquations (view : DataView) (mapped : Array (Name × Array RecField)) :
    CommandElabM Unit := do
  let rec_type := view.getExpectedType
  -- The minor premises get fresh names: a field can have the name of a constructor
  let minors ← toEqLenNames mapped
  let minorBinders ← (mapped.zip minors).mapM fun ((name, fields), minor) =>
    mkRecursorBinder view.declName name fields true minor
  let minorArgs ← minors.mapM fun minor => `(@$minor)
  -- `rec` is elaborated as an eliminator, which needs the expected type
  let recOf (t : Term) : CommandElabM Term :=
    `(($(mkCIdent <| view.declName ++ `rec) $minorArgs* $t : motive $t))

  for ((name, fields), minor) in mapped.zip minors do
    let fieldBinders ← fields.mapM fun f =>
      if f.bi.isExplicit then `(bb| ($f.id : $f.type)) else `(bb| {$f.id : $f.type})
    let ihs ← (fields.filter (·.recArgs?.isSome)).mapM fun f => f.occ f.id false recOf
    let eqn := view.shortDeclName ++ Name.mkSimple s!"rec_{name.toStringWithSep "_" true}"
    elabCommandAndTrace (header := m!"elaborating the computation rule {eqn} …") <|← `(
      theorem $(mkIdent eqn):ident { motive : $rec_type → Type _} $minorBinders* $fieldBinders* :
          $(← recOf (← mkCtorApp view.declName name fields))
            = @$minor $(fields.map (·.id))* $ihs* :=
        eq_of_heq (MvQPF.Fix.drec_mk _ _))

def genRecursors (view : DataView) : CommandElabM Unit :=
  withQPFTraceNode "attempting to generate recursors for datatype"
    (tag := "genRecursors") <| do

  let rec_type := view.getExpectedType

  let mapped ← (view.ctors.zip view.depBinders).mapM fun (ctor, dep) =>
    return (ctor.declName.replacePrefix view.declName .anonymous, ← recFields rec_type ctor dep)

  let ih_types ← mapped.mapM fun ⟨name, fields⟩ =>
    mkRecursorBinder view.declName name fields true

  elabCommandAndTrace (header := "elaborating induction principle …") <|← `(
    @[elab_as_elim, induction_eliminator]
    theorem $(view.shortDeclName ++ `ind |> mkIdent):ident
      { motive : $rec_type → Prop}
      $ih_types*
      : (val : $rec_type) → motive val
    :=
      $(mkIdent ``_root_.MvQPF.Fix.ind)
        ($(mkIdent `p) := motive)
        (match ·,· with $(← generateIndBody mapped true)))

  elabCommandAndTrace (header := "elaborating recursor …") <|← `(
    @[elab_as_elim]
    def $(view.shortDeclName ++ `rec |> mkIdent):ident
      { motive : $rec_type → Type _}
      $ih_types*
      : (val : $rec_type) → motive val
    := $(mkIdent ``MvQPF.Fix.drec)
        (match · with $(← generateRecBody mapped true)))

  let casesOnTypes ← mapped.mapM fun ⟨name, fields⟩ =>
    mkRecursorBinder view.declName name fields false

  elabCommandAndTrace (header := "elaborating casesOn (Prop) eliminator …") <|← `(
    @[elab_as_elim, cases_eliminator]
    theorem $(view.shortDeclName ++ `cases |> mkIdent):ident
      { motive : $rec_type → Prop}
      $casesOnTypes*
      : (val : $rec_type) → motive val
    := $(mkIdent ``_root_.MvQPF.Fix.ind)
        ($(mkIdent `p) := motive)
        (match ·,· with $(← generateIndBody mapped false)))

  elabCommandAndTrace (header := "elaborating casesOn (Type _) eliminator …") <|← `(
    @[elab_as_elim]
    def $(view.shortDeclName ++ `casesType |> mkIdent):ident
      { motive : $rec_type → Type _}
      $casesOnTypes*
      : (val : $rec_type) → motive val
    := $(mkIdent ``_root_.MvQPF.Fix.drec)
        (match · with $(← generateRecBody mapped false)))

  -- The computation rules belong to the recursors: if one does not elaborate, `elabData` drops
  -- them all
  genRecEquations view mapped
