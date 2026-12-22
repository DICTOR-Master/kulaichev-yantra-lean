module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P203  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P209
open YantraCert

def cell : Cell := ⟨7, 51, 7, 65, 6, 11⟩
noncomputable def codes : TC := TC.ofList [194]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P209
