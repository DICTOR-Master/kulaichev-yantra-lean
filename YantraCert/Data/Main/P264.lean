module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P258  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P264
open YantraCert

def cell : Cell := ⟨5, 14, 5, 0, 4, 4⟩
noncomputable def codes : TC := TC.ofList [0, 9, 0, 138, 226]

theorem ok : checkTree C 4 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P264
