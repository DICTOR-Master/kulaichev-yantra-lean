module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P486  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P492
open YantraCert

def cell : Cell := ⟨18, 196723, 18, 118545, 18, 136222⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P492
