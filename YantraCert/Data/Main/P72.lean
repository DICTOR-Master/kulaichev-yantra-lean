module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P66  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P72
open YantraCert

def cell : Cell := ⟨8, 67, 8, 1, 8, 59⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P72
