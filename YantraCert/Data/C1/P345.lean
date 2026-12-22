module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P339  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P345
open YantraCert

def cell : Cell := ⟨5, 23, 5, 16, 5, 7⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P345
