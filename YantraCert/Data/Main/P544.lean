module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P538  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P544
open YantraCert

def cell : Cell := ⟨6, 48, 6, 29, 6, 32⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P544
