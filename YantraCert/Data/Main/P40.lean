module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P34  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P40
open YantraCert

def cell : Cell := ⟨10, 263, 10, 4, 10, 228⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P40
