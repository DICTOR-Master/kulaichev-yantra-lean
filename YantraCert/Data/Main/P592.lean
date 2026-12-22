module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P586  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P592
open YantraCert

def cell : Cell := ⟨5, 27, 5, 22, 5, 14⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P592
