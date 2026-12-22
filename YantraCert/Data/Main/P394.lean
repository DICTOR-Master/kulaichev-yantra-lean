module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P388  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P394
open YantraCert

def cell : Cell := ⟨8, 192, 8, 114, 7, 66⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 25, 0, 9, 0, 25, 9, 9, 0, 0, 25, 0, 0, 25, 25, 9, 25]

theorem ok : checkTree C 7 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P394
