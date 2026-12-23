import Lake
open Lake DSL

package «Teorema1571ColapsoCajasSubcasoA» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1571ColapsoCajasSubcasoA» where
  roots := #[`Teorema1571ColapsoCajasSubcasoA, `Teorema1571ColapsoCajasSubcasoAVerificado]
