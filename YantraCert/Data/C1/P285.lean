module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P279  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P285
open YantraCert

def cell : Cell := ⟨7, 69, 6, 32, 6, 12⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 0, 1, 25, 1, 0, 0, 0, 41, 41, 0, 41, 41, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 1, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 0, 25, 25, 1, 25, 0, 0, 0, 25, 25, 9, 25, 0, 1, 25, 1, 0, 0, 0, 41, 41, 0, 41, 41, 1, 0, 1, 0, 41, 41, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 25, 25, 9, 25, 0, 0, 0, 25, 9, 25, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 9, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 1, 0, 0, 0, 41, 41, 0, 41, 41, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 25, 25, 0, 0, 1, 25, 25, 0, 1, 25, 0, 0, 1, 0, 0, 0, 1, 0, 25, 25, 25, 0, 0, 1, 0, 25, 25, 25, 0, 1, 0, 25, 25, 1, 0, 0, 0, 41, 41, 0, 41, 41, 1, 0, 1, 0, 41, 41, 1, 0, 0, 41, 41, 1]

theorem ok : checkTree C 17 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P285
