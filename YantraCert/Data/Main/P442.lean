module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P436  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P442
open YantraCert

def cell : Cell := ⟨18, 196723, 17, 59271, 17, 68111⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P442
