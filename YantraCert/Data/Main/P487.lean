module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P481  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P487
open YantraCert

def cell : Cell := ⟨20, 786892, 20, 474178, 20, 544895⟩
noncomputable def codes : TC := TC.ofList [0, 9, 25]

theorem ok : checkTree C 3 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P487
