module

public import YantraCert.V4.Sys

@[expose] public section

set_option maxHeartbeats 4000000

namespace YantraCert.V4

theorem slopeD : ∀ x m : Fin 18 → ℝ, ∀ k, (FeD k).ev (env1 x) - (FeD k).ev (env1 m) =
    ∑ j, (SeD k j).ev (env2 x m) * (x j - m j) := by
  intro x m k
  fin_cases k <;>
  simp only [FeD, SeD, FeLD, SeLD, List.getD_cons_zero, List.getD_cons_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
    IE.ev, env1, env2, Fin.val_zero, Fin.val_succ, Fin.isValue] <;>
  norm_num <;> ring

end YantraCert.V4
