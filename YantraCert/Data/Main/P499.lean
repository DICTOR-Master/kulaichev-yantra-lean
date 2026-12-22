module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P493  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P499
open YantraCert

def cell : Cell := ⟨16, 49180, 16, 29637, 15, 17027⟩
noncomputable def codes : TC := TC.ofList [25]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P499
