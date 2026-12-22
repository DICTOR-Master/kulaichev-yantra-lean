module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P601  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P607
open YantraCert

def cell : Cell := ⟨7, 108, 6, 46, 6, 31⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P607
