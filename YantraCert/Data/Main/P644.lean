module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P638  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P644
open YantraCert

def cell : Cell := ⟨8, 222, 8, 191, 8, 125⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 0, 0, 25, 25, 9, 0, 0, 25, 25, 9, 9, 9, 0, 0, 0, 0, 25, 9, 0, 25, 9, 9, 9, 9]

theorem ok : checkTree C 9 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P644
