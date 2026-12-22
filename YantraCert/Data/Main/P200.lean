module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P194  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P200
open YantraCert

def cell : Cell := ⟨6, 21, 6, 0, 6, 14⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P200
