module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P533  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P539
open YantraCert

def cell : Cell := ⟨9, 384, 9, 231, 9, 267⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P539
