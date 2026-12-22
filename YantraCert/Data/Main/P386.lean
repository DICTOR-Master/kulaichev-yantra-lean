module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P380  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P386
open YantraCert

def cell : Cell := ⟨4, 11, 4, 7, 4, 9⟩
noncomputable def codes : TC := TC.ofList [0, 9, 9]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P386
