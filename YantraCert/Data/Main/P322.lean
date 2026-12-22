module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P316  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P322
open YantraCert

def cell : Cell := ⟨6, 45, 5, 10, 5, 15⟩
noncomputable def codes : TC := TC.ofList [0, 0, 9, 0, 0, 0, 0, 25, 9, 0, 25, 25, 0, 0, 25, 9, 0, 25, 25, 0, 58, 0, 9, 25, 0, 9, 0, 0, 0, 0, 0, 25, 0, 9, 25, 9, 0, 0, 25, 0, 25, 9, 25, 0, 0, 0, 0, 9, 0, 0, 25, 25, 9, 0, 9, 0, 0, 0, 9, 0, 0, 25, 0, 9, 25, 25, 0, 9, 0, 0, 41, 41, 0, 25, 0, 9, 25, 9, 9, 0, 0, 0, 0, 0, 25, 25, 25, 9, 0, 0, 0, 0, 0, 9, 25, 9, 0, 0, 9, 0, 25, 25, 9, 0, 25, 25, 9, 0, 25, 0, 25, 25, 0, 0, 9, 0, 25, 25, 0, 9, 0, 25, 25]

theorem ok : checkTree C 16 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P322
