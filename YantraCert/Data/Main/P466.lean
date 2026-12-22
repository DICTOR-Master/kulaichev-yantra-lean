module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P460  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P466
open YantraCert

def cell : Cell := ⟨20, 786891, 20, 474177, 20, 544895⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P466
