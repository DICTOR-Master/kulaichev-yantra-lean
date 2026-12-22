module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P760  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P766
open YantraCert

def cell : Cell := ⟨8, 217, 7, 88, 7, 64⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 9, 0, 9, 0, 25, 25, 0, 9, 0, 9, 0, 25, 0, 9, 25, 0, 0, 9, 0, 25, 25, 0, 9, 0, 25, 25, 0, 0, 0, 0, 0, 25, 0, 25, 25, 25, 9, 0, 0, 0, 0, 0, 25, 25, 25, 0, 0, 25, 25, 0, 25, 9, 0, 25, 25, 9, 9, 0, 0, 0, 0, 9, 0, 9, 0, 0, 9, 25, 0, 9, 0, 9, 25, 0, 9, 0, 9, 0, 0, 9, 0, 9, 25, 0, 9, 0, 9, 25, 0, 0, 9, 0, 0, 25, 25, 25, 0, 9, 0, 0, 0, 25, 25, 0, 0, 9, 25, 0, 25, 25, 0, 25, 25, 0, 0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 0, 0, 25, 25, 9, 0, 0, 0, 41, 0, 9, 41, 0, 25, 25, 0, 0, 41, 0, 41, 9, 9, 0, 0, 25, 9, 0, 0, 25, 25, 9, 9, 0, 0, 0, 0, 0, 0, 0, 9, 0, 41, 25, 0, 9, 0, 41, 41, 0, 41, 0, 41, 41, 0, 0, 0, 0, 41, 9, 9, 0, 0, 41, 9, 9, 9, 0, 0, 0, 0, 9, 0, 41, 41, 0, 9, 0, 41, 41, 0, 0, 41, 41, 0, 0, 9, 41, 0, 41, 41, 0, 0, 0, 0, 41, 9, 9, 0, 0, 41, 9, 9, 9, 0, 0, 0, 25, 25, 9, 0, 0, 0, 25, 0, 41, 9, 25, 9, 9, 9]

theorem ok : checkTree C 14 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P766
