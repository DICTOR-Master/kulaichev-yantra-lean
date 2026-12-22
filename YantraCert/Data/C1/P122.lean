module

public import YantraCert.Data.C1.Polys
import YantraCert.Data.C1.P116  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.C1.P122
open YantraCert

def cell : Cell := ⟨6, 20, 6, 32, 6, 10⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.C1.P122
