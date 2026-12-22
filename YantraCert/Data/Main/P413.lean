module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P407  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P413
open YantraCert

def cell : Cell := ⟨13, 6146, 12, 1852, 12, 2128⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P413
