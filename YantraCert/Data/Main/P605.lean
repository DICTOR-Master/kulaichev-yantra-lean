module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P599  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P605
open YantraCert

def cell : Cell := ⟨5, 27, 5, 23, 5, 14⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P605
