module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P334  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P340
open YantraCert

def cell : Cell := ⟨6, 47, 5, 12, 5, 16⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 0, 9, 0, 25, 25, 0, 9, 0, 25, 25, 0, 58, 0, 9, 25, 0, 0, 0, 0, 9, 25, 9, 0, 0, 9, 25, 9, 0, 58, 58, 0, 0, 0, 0, 9, 0, 0, 25, 25, 25, 0, 9, 0, 0, 25, 0, 0, 9, 9, 0, 25, 25, 0, 25, 25, 0, 0, 9, 0, 25, 9, 0, 9, 0, 25, 9, 0, 0, 0, 0, 9, 25, 9, 0, 0, 9, 25, 9, 0, 0, 0, 25, 25, 9, 0, 0, 25, 25, 9]

theorem ok : checkTree C 11 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P340
