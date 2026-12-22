module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P573  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P579
open YantraCert

def cell : Cell := ⟨4, 12, 4, 7, 4, 9⟩
noncomputable def codes : TC := TC.ofList [0, 9, 0, 0, 9, 9, 0, 9, 9]

theorem ok : checkTree C 5 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P579
