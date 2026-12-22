module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P230  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P236
open YantraCert

def cell : Cell := ⟨7, 46, 7, 3, 6, 16⟩
noncomputable def codes : TC := TC.ofList [290]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P236
