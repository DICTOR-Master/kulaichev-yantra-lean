module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P166  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P172
open YantraCert

def cell : Cell := ⟨8, 79, 8, 2, 8, 60⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P172
