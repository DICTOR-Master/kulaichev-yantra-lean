module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P37  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P43
open YantraCert

def cell : Cell := ⟨10, 263, 10, 5, 9, 114⟩
noncomputable def codes : TC := TC.ofList [290]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P43
