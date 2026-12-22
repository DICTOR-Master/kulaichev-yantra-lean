module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P13  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P19
open YantraCert

def cell : Cell := ⟨9, 130, 9, 257, 8, 45⟩
noncomputable def codes : TC := TC.ofList [0, 1, 41]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P19
