module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P269  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P275
open YantraCert

def cell : Cell := ⟨7, 65, 7, 65, 6, 12⟩
noncomputable def codes : TC := TC.ofList [0, 0, 41, 41, 1]

theorem ok : checkTree C 4 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P275
