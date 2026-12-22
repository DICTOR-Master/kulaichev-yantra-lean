module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P644  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P650
open YantraCert

def cell : Cell := ⟨4, 12, 3, 6, 3, 3⟩
noncomputable def codes : TC := TC.ofList [306]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P650
