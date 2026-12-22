module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P135  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P141
open YantraCert

def cell : Cell := ⟨8, 83, 8, 129, 7, 23⟩
noncomputable def codes : TC := TC.ofList [194]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P141
