module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P485  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P491
open YantraCert

def cell : Cell := ⟨19, 393447, 18, 118544, 18, 136223⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P491
