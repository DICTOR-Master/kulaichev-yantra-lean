module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P268  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P274
open YantraCert

def cell : Cell := ⟨1, 0, 1, 0, 1, 1⟩
noncomputable def codes : TC := TC.ofList [0, 194, 210]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P274
