module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P511  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P517
open YantraCert

def cell : Cell := ⟨15, 24590, 14, 7410, 14, 8514⟩
noncomputable def codes : TC := TC.ofList [41]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P517
