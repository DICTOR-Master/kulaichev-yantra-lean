module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P142  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P148
open YantraCert

def cell : Cell := ⟨8, 74, 8, 1, 8, 61⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P148
