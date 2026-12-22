module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P441  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P447
open YantraCert

def cell : Cell := ⟨16, 49180, 16, 29636, 16, 34054⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P447
