module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P602  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P608
open YantraCert

def cell : Cell := ⟨7, 109, 7, 92, 7, 62⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P608
