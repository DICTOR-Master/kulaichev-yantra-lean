module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P311  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P317
open YantraCert

def cell : Cell := ⟨4, 11, 4, 4, 3, 3⟩
noncomputable def codes : TC := TC.ofList [0, 0, 9, 9, 0, 0, 0, 0, 9, 9, 0, 0, 82, 0, 0, 0, 58, 0, 9, 25, 58, 0, 0, 25, 0, 25, 9, 58, 82, 0, 0, 9, 9, 0, 0, 0, 0, 0, 0, 9, 0, 25, 25, 0, 9, 0, 25, 25, 0, 58, 0, 9, 9, 0, 0, 0, 0, 9, 25, 9, 0, 0, 9, 25, 9, 0, 58, 0, 25, 9, 0, 0, 0, 0, 9, 0, 0, 25, 0, 0, 25, 9, 25, 25, 0, 9, 0, 0, 0, 0, 0, 25, 0, 9, 0, 25, 25, 9, 0, 0, 25, 0, 0, 9, 25, 9, 25, 0, 0, 0, 0, 9, 0, 41, 0, 25, 25, 0, 9, 0, 41, 41, 9, 0, 0, 0, 0, 9, 25, 9, 0, 0, 9, 41, 9, 0, 25, 0, 0, 25, 25, 9, 0, 25, 0, 9, 0, 25, 25, 0, 0, 9, 9, 0, 9, 9, 0, 0, 0, 0, 9, 25, 9, 0, 0, 9, 0, 25, 0, 25, 9, 9, 0, 0, 0, 25, 25, 9, 0, 0, 25, 25, 9, 0, 0, 9, 0, 58, 82, 0, 9, 0, 0, 58, 0, 25, 25, 58, 82]

theorem ok : checkTree C 20 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P317
