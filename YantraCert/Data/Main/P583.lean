module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P577  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P583
open YantraCert

def cell : Cell := ⟨2, 3, 2, 1, 2, 3⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 9, 9, 0, 9, 9, 0, 0, 9, 9, 0, 9, 9, 0, 0, 0, 9, 9, 0, 9, 9, 0, 0, 9, 9, 0, 9, 9]

theorem ok : checkTree C 6 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P583
