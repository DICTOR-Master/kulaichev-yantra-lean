module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P110  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P116
open YantraCert

def cell : Cell := ⟨7, 35, 7, 1, 6, 14⟩
noncomputable def codes : TC := TC.ofList [290]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P116
