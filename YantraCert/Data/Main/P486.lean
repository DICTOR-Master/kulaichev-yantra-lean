module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P480  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P486
open YantraCert

def cell : Cell := ⟨21, 1573785, 20, 474178, 20, 544894⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P486
