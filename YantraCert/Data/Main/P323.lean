module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P317  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P323
open YantraCert

def cell : Cell := ⟨5, 22, 5, 11, 5, 14⟩
noncomputable def codes : TC := TC.ofList [0, 9, 9]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P323
