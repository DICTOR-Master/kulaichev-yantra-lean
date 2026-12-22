module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P7  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P13
open YantraCert

def cell : Cell := ⟨9, 129, 9, 257, 8, 45⟩
noncomputable def codes : TC := TC.ofList [41]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P13
