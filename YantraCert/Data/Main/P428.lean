module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P422  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P428
open YantraCert

def cell : Cell := ⟨18, 196720, 17, 59270, 17, 68111⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P428
