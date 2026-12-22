module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P143  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P149
open YantraCert

def cell : Cell := ⟨8, 75, 8, 0, 7, 30⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P149
