module

public import YantraCert.Data.Main.Polys
import YantraCert.Data.Main.P457  -- build order (memory): six lanes of cell certificates, so a parallel build holds at most six

@[expose] public section

namespace YantraCert.Data.Main.P463
open YantraCert

def cell : Cell := ⟨22, 3147566, 22, 1896709, 22, 2179579⟩
noncomputable def codes : TC := TC.ofList [9]

theorem ok : checkTree C 2 cell codes = true := by decide +kernel

end YantraCert.Data.Main.P463
