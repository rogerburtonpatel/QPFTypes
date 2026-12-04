import Qpf

/-- info: MvQPF.Arrow ?α : CurriedTypeFun 1 -/
#guard_msgs in
  #check MvQPF.Arrow ?α

data Arrow (α : Type _) β
  | mk : (α → β) → Arrow α β

/-- info: Arrow : Type → CurriedTypeFun 1 -/
#guard_msgs in
  #check (Arrow : Type → Type → Type)

/-- info: Arrow : Type 1 → CurriedTypeFun 1 -/
#guard_msgs in
  #check (Arrow : Type 1 → Type 1 → Type 1)

data HigherUniv (α : Type 2) β
  | mk : (α → β) → β → HigherUniv α β

example {α β : Type 2} {motive : HigherUniv α β → Type 2} := @HigherUniv.casesType α β motive
