module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P358  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P364
open YantraCert

def cell : Cell := ⟨7, 95, 7, 56, 7, 67⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P364
