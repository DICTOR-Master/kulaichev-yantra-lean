module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P473  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P479
open YantraCert

def cell : Cell := ⟨20, 786891, 20, 474179, 19, 272447⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P479
