module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P325  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P331
open YantraCert

def cell : Cell := ⟨3, 4, 2, 1, 2, 2⟩
noncomputable def codes : TC := TC.ofList [210]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P331
