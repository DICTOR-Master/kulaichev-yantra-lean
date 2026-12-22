module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P243  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P249
open YantraCert

def cell : Cell := ⟨6, 25, 6, 0, 5, 8⟩
noncomputable def codes : TC := TC.ofList [226]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P249
