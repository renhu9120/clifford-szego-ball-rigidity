import Lake
open Lake DSL

package szegoDomain

require «clifford-analysis-lean» from git
  "https://github.com/brackxm/clifford-analysis-lean.git" @ "v0.6.0"

lean_lib Szego where
  srcDir := ".."

@[default_target]
lean_lib SzegoDomain
