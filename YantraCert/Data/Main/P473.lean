module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P467  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P473
open YantraCert

def cell : Cell := ⟨23, 6295134, 22, 1896712, 22, 2179579⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P473
