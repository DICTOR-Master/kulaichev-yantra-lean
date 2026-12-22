module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P401  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P407
open YantraCert

def cell : Cell := ⟨13, 6147, 13, 3703, 13, 4257⟩
noncomputable def codes : TC := TC.ofList [0, 9, 25]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P407
