module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P226  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P232
open YantraCert

def cell : Cell := ⟨6, 23, 6, 0, 5, 8⟩
noncomputable def codes : TC := TC.ofList [0, 138, 138]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P232
