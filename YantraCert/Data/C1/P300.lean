module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P294  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P300
open YantraCert

def cell : Cell := ⟨7, 74, 6, 32, 6, 12⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 9, 25, 25, 0, 0, 9, 25, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 1, 0, 0, 41, 41, 0, 41, 41, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 1, 0, 0, 41, 41, 0, 41, 41, 0, 1, 0, 0, 41, 41, 0, 41, 41, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 1, 0, 0, 41, 41, 0, 41, 41, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 1, 0, 0, 41, 41, 0, 41, 41, 0, 1, 0, 0, 41, 41, 0, 41, 41, 9, 0, 0, 0, 41, 25, 0, 41, 25, 9]

theorem ok : checkTree C 16 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P300
