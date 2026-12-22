module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P632  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P638
open YantraCert

def cell : Cell := ⟨8, 223, 7, 94, 7, 62⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 0, 0, 25, 25, 9, 9, 0, 0, 0, 25, 25, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 25, 0, 25, 9, 9, 9, 0, 0, 0, 0, 25, 9, 0, 0, 25, 25, 9, 9, 9, 9, 9]

theorem ok : checkTree C 11 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P638
