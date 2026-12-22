module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P643  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P649
open YantraCert

def cell : Cell := ⟨3, 6, 3, 6, 3, 2⟩
noncomputable def codes : TC := TC.ofList [0, 9, 9]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P649
