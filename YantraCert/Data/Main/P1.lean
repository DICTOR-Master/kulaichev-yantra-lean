module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.C1.P382  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P1
open YantraCert

def cell : Cell := ⟨3, 2, 3, 0, 3, 0⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P1
