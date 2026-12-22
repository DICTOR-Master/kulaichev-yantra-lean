module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P535  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P541
open YantraCert

def cell : Cell := ⟨8, 193, 7, 57, 7, 66⟩
noncomputable def codes : TC := TC.ofList [0, 0, 9, 25, 0, 9, 0, 25, 25]

theorem ok : checkTree C 5 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P541
