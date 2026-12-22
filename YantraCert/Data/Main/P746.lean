module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P740  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P746
open YantraCert

def cell : Cell := ⟨7, 107, 7, 86, 7, 64⟩
noncomputable def codes : TC := TC.ofList [0, 9, 0, 0, 9, 0, 9, 0, 0, 9, 0, 9, 25, 0, 9, 0, 9, 25, 0, 9, 0, 9, 0, 0, 9, 0, 9, 0, 25, 25, 0, 9, 0, 9, 0, 0, 9, 25, 0, 9, 0, 9, 25]

theorem ok : checkTree C 12 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P746
