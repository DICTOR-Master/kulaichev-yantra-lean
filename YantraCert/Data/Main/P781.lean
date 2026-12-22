module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P775  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P781
open YantraCert

def cell : Cell := ⟨6, 55, 5, 22, 5, 16⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 9, 9, 9, 0, 0, 9, 9, 9]

theorem ok : checkTree C 5 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P781
