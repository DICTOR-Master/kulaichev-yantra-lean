module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P38  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P44
open YantraCert

def cell : Cell := ⟨9, 131, 9, 2, 9, 115⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P44
