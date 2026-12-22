module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P174  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P180
open YantraCert

def cell : Cell := ⟨4, 5, 4, 0, 4, 2⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P180
