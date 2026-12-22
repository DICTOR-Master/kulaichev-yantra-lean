module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P629  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P635
open YantraCert

def cell : Cell := ⟨7, 110, 7, 95, 6, 31⟩
noncomputable def codes : TC := TC.ofList [0, 0, 0, 0, 9, 0, 9, 9, 0, 9, 0, 9, 9, 0, 0, 9, 0, 0, 0, 9, 0, 0, 25, 25, 0, 0, 25, 25, 25, 0, 9, 0, 25, 0, 25, 25, 0, 0, 0, 0, 0, 9, 0, 25, 25, 0, 9, 25, 0, 0, 0, 9, 0, 25, 25, 0, 25, 0, 25, 25, 0, 0, 9, 25, 0, 25, 25, 0, 0, 0, 0, 25, 9, 9, 0, 25, 9, 9, 0, 0, 0, 0, 9, 25, 25, 0, 0, 0, 9, 25, 0, 25, 25, 0, 0, 9, 25, 0, 25, 25, 0, 0, 0, 25, 9, 25, 9, 0, 9, 0, 0, 0, 9, 0, 25, 25, 0, 9, 0, 25, 25, 0, 0, 0, 0, 25, 25, 0, 0, 25, 25, 0, 25, 25, 0, 0, 25, 25, 9, 0, 0, 25, 0, 25, 25, 0, 0, 25, 25, 9, 0, 0, 0, 0, 0, 0, 0, 9, 25, 0, 25, 25, 0, 0, 9, 25, 0, 25, 25, 0, 0, 0, 25, 25, 0, 25, 9, 0, 0, 25, 25, 0, 25, 9, 0, 9, 9, 0, 0, 0, 0, 25, 25, 26, 0, 0, 0, 25, 25, 0, 25, 9, 0, 0, 25, 25, 0, 25, 9, 0, 9, 9, 0, 0, 0, 0, 0, 0, 0, 25, 25, 9, 9, 0, 0, 25, 9, 9, 9, 9, 0, 0, 0, 0, 0, 25, 9, 9, 0, 0, 25, 9, 9, 9, 9]

theorem ok : checkTree C 14 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P635
