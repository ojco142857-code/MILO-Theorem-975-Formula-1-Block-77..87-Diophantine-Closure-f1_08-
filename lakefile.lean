import Lake
open Lake DSL

package «Teorema975BloqueF108» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema975BloqueF108» where
  roots := #[`Teorema975BloqueF108, `Teorema975BloqueF108Verificado]
