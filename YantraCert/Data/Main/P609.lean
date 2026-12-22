module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P603  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P609
open YantraCert

def cell : Cell := ⟨8, 218, 7, 92, 7, 63⟩
noncomputable def codes : TC := TC.ofList [0, 0, 9, 0, 9, 0, 0, 9, 0, 25, 0, 25, 25, 0, 9, 0, 25, 25, 0, 9, 0, 9, 0, 0, 9, 0, 25, 25, 0, 9, 0, 25, 25]

theorem ok : checkTree C 9 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P609
