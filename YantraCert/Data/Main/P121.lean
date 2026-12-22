module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P115  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P121
open YantraCert

def cell : Cell := ⟨7, 36, 7, 0, 7, 28⟩
noncomputable def codes : TC := TC.ofList [1]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P121
