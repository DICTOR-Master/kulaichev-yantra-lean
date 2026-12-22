module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P494  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P500
open YantraCert

def cell : Cell := ⟨16, 49181, 15, 14818, 15, 17027⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P500
