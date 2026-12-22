module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P476  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P482
open YantraCert

def cell : Cell := ⟨19, 393446, 19, 237088, 18, 136223⟩
noncomputable def codes : TC := TC.ofList [41]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P482
