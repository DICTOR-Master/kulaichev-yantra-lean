module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P353  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P359
open YantraCert

def cell : Cell := ⟨8, 191, 8, 112, 7, 66⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 9, 25, 0, 9, 0, 0, 25, 0, 0, 0, 25, 0, 25, 9, 25, 9, 25, 25, 0, 9, 25]

theorem ok : checkTree C 12 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P359
