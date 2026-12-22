module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P351  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P357
open YantraCert

def cell : Cell := ⟨7, 94, 6, 28, 6, 33⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 9, 0, 0, 0, 9, 25, 9, 0, 25, 9, 9, 0, 0, 9, 0, 25, 25, 9]

theorem ok : checkTree C 8 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P357
