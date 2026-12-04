import Lake
open Lake DSL

package qpf {
  allowNonModules := true
}

@[default_target]
lean_lib Qpf

lean_lib Test

lean_lib QpfITree

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"@"v4.36.0"
