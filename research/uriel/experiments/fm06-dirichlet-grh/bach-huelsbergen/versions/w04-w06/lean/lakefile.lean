import Lake
open Lake DSL
package fm06_obstruction where
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
@[default_target]
lean_lib FM06 where
  roots := #[`FM06.PrimeOrder, `FM06.InverseObstruction]
