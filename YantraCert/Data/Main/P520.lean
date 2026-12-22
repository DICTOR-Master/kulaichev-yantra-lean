module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P514  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P520
open YantraCert

def cell : Cell := ⟨14, 12295, 14, 7410, 14, 8515⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P520
