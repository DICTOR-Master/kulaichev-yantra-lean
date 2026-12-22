module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P108  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P114
open YantraCert

def cell : Cell := ⟨8, 79, 8, 128, 8, 47⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P114
