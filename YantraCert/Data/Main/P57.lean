module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P51  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P57
open YantraCert

def cell : Cell := ⟨9, 133, 9, 3, 8, 57⟩
noncomputable def codes : TC := TC.ofList [290]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P57
