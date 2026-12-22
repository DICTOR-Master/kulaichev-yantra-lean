module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P127  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P133
open YantraCert

def cell : Cell := ⟨8, 73, 8, 1, 8, 58⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P133
