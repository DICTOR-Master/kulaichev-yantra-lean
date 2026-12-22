module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P465  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P471
open YantraCert

def cell : Cell := ⟨22, 3147566, 21, 948356, 21, 1089789⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P471
