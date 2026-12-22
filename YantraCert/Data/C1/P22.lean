module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P16  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P22
open YantraCert

def cell : Cell := ⟨10, 263, 9, 256, 9, 91⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 1, 41, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 1, 41, 1, 0, 41, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 1, 41, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 25, 0, 1, 41, 1, 0, 41, 1, 1, 41]

theorem ok : checkTree C 17 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P22
