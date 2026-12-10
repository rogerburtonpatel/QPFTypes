import Qpf
import Test.Arrow
import Test.Dead
import Test.DeadWrap
import Test.Dependent
import Test.List
import Test.Misc
import Test.Tree
import Test.WithBindersInCtor
import Test.Wrap

/-!
# Which types have recursors

`data` generates `ind`, `rec`, `cases` and `casesType`, and a computation rule `rec_c` of `rec`
for every constructor `c`, on a best-effort basis: a type for which one of them fails is defined
without any of them. This file pins which `data` types of the tests have them.
-/

open Lean Elab Command in
/-- `#recursors T` shows which of `T.ind`, `T.rec`, `T.cases` and `T.casesType` exist -/
elab "#recursors " ids:ident+ : command => do
  let env ← getEnv
  let lines ← ids.mapM fun id => do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    return m!"{n}: {#[`ind, `rec, `cases, `casesType].filter (env.contains <| n ++ ·)}"
  logInfo (MessageData.joinSep lines.toList "\n")

/--
info: Test.QpfList: [ind, rec, cases, casesType]
QpfListWithBinder: [ind, rec, cases, casesType]
Wrap: [ind, rec, cases, casesType]
Wrap₂: [ind, rec, cases, casesType]
Wrap₃: [ind, rec, cases, casesType]
Test.Wrap: [ind, rec, cases, casesType]
Test.DeadWrap: [ind, rec, cases, casesType]
QpfList₂: [ind, rec, cases, casesType]
QpfList₃: [ind, rec, cases, casesType]
PairOf: [ind, rec, cases, casesType]
RepAfterConst: [ind, rec, cases, casesType]
QpfList₄: [ind, rec, cases, casesType]
QpfList₅: [ind, rec, cases, casesType]
Arrow: [ind, rec, cases, casesType]
HigherUniv: [ind, rec, cases, casesType]
W: [ind, rec, cases, casesType]
FinTree: [ind, rec, cases, casesType]
Branch: [ind, rec, cases, casesType]
AllTree: [ind, rec, cases, casesType]
Shadow: [ind, rec, cases, casesType]
Wide: [ind, rec, cases, casesType]
-/
#guard_msgs in
  #recursors Test.QpfList QpfListWithBinder Wrap Wrap₂ Wrap₃ Test.Wrap Test.DeadWrap QpfList₂
    QpfList₃ PairOf RepAfterConst QpfList₄ QpfList₅ Arrow HigherUniv W FinTree Branch AllTree
    Shadow Wide

-- The recursive type below another type constructor is not supported
/--
info: QpfTree: []
QpfTest: []
QpfTreeInTreeTest: []
QpfListInListTest: []
-/
#guard_msgs in
  #recursors QpfTree QpfTest QpfTreeInTreeTest QpfListInListTest

-- Recursors that do not elaborate are dropped, with a warning: in them, the type `Nat` of `n`
-- refers to the constructor `Val.Nat`
/-- warning: Could not generate recursors for Val, see `set_option trace.QPF true` -/
#guard_msgs in
data Val α where
  | Nat (n : Nat)
  | pair (a : α) (v w : Val α)

example : Val Bool := .pair true (.Nat 1) (.Nat 2)

-- The computation rules are dropped together with the recursors: the rule `rec_c` of the
-- constructor `c` has the name of the constructor `rec_c`
/-- warning: Could not generate recursors for Clash, see `set_option trace.QPF true` -/
#guard_msgs in
data Clash α where
  | c
  | rec_c (a : α)

example : Clash Nat := .rec_c 1

/--
info: Val: []
Clash: []
-/
#guard_msgs in
  #recursors Val Clash
