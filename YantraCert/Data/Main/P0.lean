module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.C1.P381  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P0
open YantraCert

def cell : Cell := ⟨2, 0, 1, 0, 1, 0⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 1, 0, 0, 11, 33, 0, 11, 33, 290, 0, 0, 1, 0, 0, 11, 33, 0, 11, 290, 290, 0, 1, 9, 290]

theorem ok : checkTree C 9 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P0
