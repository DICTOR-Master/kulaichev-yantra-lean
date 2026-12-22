module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.C2.P0  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P5
open YantraCert

def cell : Cell := ⟨9, 128, 9, 2, 9, 112⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P5
