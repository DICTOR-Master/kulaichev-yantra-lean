module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P536  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P542
open YantraCert

def cell : Cell := ⟨7, 96, 7, 57, 7, 67⟩
noncomputable def codes : TC := TC.ofList [0, 9, 9]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P542
