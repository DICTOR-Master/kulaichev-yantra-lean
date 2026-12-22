module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.C1.P384  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P3
open YantraCert

def cell : Cell := ⟨5, 8, 5, 0, 5, 6⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P3
