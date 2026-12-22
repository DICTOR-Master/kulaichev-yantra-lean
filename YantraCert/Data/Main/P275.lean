module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P269  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P275
open YantraCert

def cell : Cell := ⟨1, 0, 1, 1, 0, 0⟩
noncomputable def codes : TC := TC.ofList [290]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P275
