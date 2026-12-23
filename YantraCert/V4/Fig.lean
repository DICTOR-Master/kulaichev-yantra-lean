module

public import YantraCert.V4.Sys
public import YantraCert.V4.Defs
public import YantraCert.V4.DataK
public import YantraCert.V4.DataD

@[expose] public section

set_option maxHeartbeats 4000000

/-!
# The figure of 18 unknowns, and what its equations say

`mk x` is the yantra with base depths `x 0..x 8`, half-widths `x 9..x 17`, and the apexes that Huet's conditions fix
(`a = (b5, b8, 1, b7, b6, b1, 0, b0, b2)`). Equations `0..15` of either system are Huet's inscribed great triangles, the
nine marmas, the three corner touches, (b) and (c); equation 16 is (d) squared; equation 17 is (a)'s equal heights (case K)
or the Cleo-Antonius product (case D).
-/

namespace YantraCert.V4
open YantraCert.Y

/-- the yantra of 18 unknowns, with the apexes fixed by Huet's conditions -/
noncomputable def mk (x : Fin 18 → ℝ) : Yantra :=
  ⟨fun i => env1 x i.val, fun i => env1 x (9 + i.val),
    ![env1 x 5, env1 x 8, 1, env1 x 7, env1 x 6, env1 x 1, 0, env1 x 0, env1 x 2]⟩

lemma FeD_eq (k : Fin 18) (hk : k.val < 17) : FeD k = FeK k := by
  fin_cases k <;> first | rfl | (simp at hk)

section
variable (x : Fin 18 → ℝ)

lemma huet_of (h : ∀ k : Fin 18, k.val < 14 → (FeK k).ev (env1 x) = 0) : (mk x).Huet := by
  have h0 := h ⟨0, by decide⟩ (by decide); have h1 := h ⟨1, by decide⟩ (by decide); have h2 := h ⟨2, by decide⟩ (by decide); have h3 := h ⟨3, by decide⟩ (by decide)
  have h4 := h ⟨4, by decide⟩ (by decide); have h5 := h ⟨5, by decide⟩ (by decide); have h6 := h ⟨6, by decide⟩ (by decide); have h7 := h ⟨7, by decide⟩ (by decide)
  have h8 := h ⟨8, by decide⟩ (by decide); have h9 := h ⟨9, by decide⟩ (by decide); have h10 := h ⟨10, by decide⟩ (by decide); have h11 := h ⟨11, by decide⟩ (by decide)
  have h12 := h ⟨12, by decide⟩ (by decide); have h13 := h ⟨13, by decide⟩ (by decide)
  simp only [FeK, FeLK, List.getD_cons_zero, List.getD_cons_succ, IE.ev, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.val_mk] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [mk, Yantra.leg, Yantra.base, lineThrough, Concurrent, OnCircle, Fin.isValue, Matrix.cons_val_zero,
     Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;>
    norm_num
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination h6
  · linear_combination h7
  · linear_combination h8
  · linear_combination h9
  · linear_combination h10
  · linear_combination h11
  · linear_combination h12
  · linear_combination h13

end

/-- one interval test on the box of a certificate -/
lemma tst (D : KData) (x : Fin 18 → ℝ) (hx : RBox D.c D.r x) (e : IE)
    (h : 0 < (e.iv (lo1 D.c D.r) (hi1 D.c D.r)).1) : 0 < e.ev (env1 x) :=
  IE.pos_of _ _ _ (env1_bounds _ _ x hx) e h

def testList : List IE := [
  (.sub (.v 1) (.v 0)),
  (.sub (.v 2) (.v 1)),
  (.sub (.v 3) (.v 2)),
  (.sub (.v 4) (.v 3)),
  (.sub (.v 5) (.v 4)),
  (.sub (.v 6) (.v 5)),
  (.sub (.v 7) (.v 6)),
  (.sub (.v 8) (.v 7)),
  (.v 9),
  (.v 10),
  (.v 11),
  (.v 12),
  (.v 13),
  (.v 14),
  (.v 15),
  (.v 16),
  (.v 17),
  (.sub (.v 5) (.v 0)),
  (.sub (.v 8) (.v 1)),
  (.sub (.c 1 1) (.v 2)),
  (.sub (.v 7) (.v 3)),
  (.sub (.v 6) (.v 4)),
  (.sub (.v 5) (.v 1)),
  (.v 6),
  (.sub (.v 7) (.v 0)),
  (.sub (.v 8) (.v 2)),
  (.sub (.v 1) (.add (.mul (.v 1) (.v 1)) (.mul (.v 10) (.v 10)))),
  (.sub (.v 3) (.add (.mul (.v 3) (.v 3)) (.mul (.v 12) (.v 12)))),
  (.sub (.v 4) (.add (.mul (.v 4) (.v 4)) (.mul (.v 13) (.v 13)))),
  (.sub (.v 5) (.add (.mul (.v 5) (.v 5)) (.mul (.v 14) (.v 14)))),
  (.sub (.v 7) (.add (.mul (.v 7) (.v 7)) (.mul (.v 16) (.v 16)))),
  (.sub (.c 1 2) (.v 4)),
  (.sub (.v 5) (.c 1 2))]

/-- the strict signs that admissibility and (d) need -/
def Signs (x : Fin 18 → ℝ) : Prop :=
  env1 x 0 < env1 x 1 ∧
  env1 x 1 < env1 x 2 ∧
  env1 x 2 < env1 x 3 ∧
  env1 x 3 < env1 x 4 ∧
  env1 x 4 < env1 x 5 ∧
  env1 x 5 < env1 x 6 ∧
  env1 x 6 < env1 x 7 ∧
  env1 x 7 < env1 x 8 ∧
  0 < env1 x 9 ∧
  0 < env1 x 10 ∧
  0 < env1 x 11 ∧
  0 < env1 x 12 ∧
  0 < env1 x 13 ∧
  0 < env1 x 14 ∧
  0 < env1 x 15 ∧
  0 < env1 x 16 ∧
  0 < env1 x 17 ∧
  env1 x 0 < env1 x 5 ∧
  env1 x 1 < env1 x 8 ∧
  env1 x 2 < 1 ∧
  env1 x 3 < env1 x 7 ∧
  env1 x 4 < env1 x 6 ∧
  env1 x 1 < env1 x 5 ∧
  0 < env1 x 6 ∧
  env1 x 0 < env1 x 7 ∧
  env1 x 2 < env1 x 8 ∧
  env1 x 10 ^ 2 + env1 x 1 ^ 2 - env1 x 1 < 0 ∧
  env1 x 12 ^ 2 + env1 x 3 ^ 2 - env1 x 3 < 0 ∧
  env1 x 13 ^ 2 + env1 x 4 ^ 2 - env1 x 4 < 0 ∧
  env1 x 14 ^ 2 + env1 x 5 ^ 2 - env1 x 5 < 0 ∧
  env1 x 16 ^ 2 + env1 x 7 ^ 2 - env1 x 7 < 0 ∧
  env1 x 4 < 1 / 2 ∧
  1 / 2 < env1 x 5

lemma signs_of (D : KData) (x : Fin 18 → ℝ) (hx : RBox D.c D.r x)
    (h : ∀ e ∈ testList, 0 < (e.iv (lo1 D.c D.r) (hi1 D.c D.r)).1) : Signs x := by
  have a : ∀ e ∈ testList, 0 < e.ev (env1 x) := fun e he => tst D x hx e (h e he)
  have a0 := a (.sub (.v 1) (.v 0)) (by simp [testList])
  have a1 := a (.sub (.v 2) (.v 1)) (by simp [testList])
  have a2 := a (.sub (.v 3) (.v 2)) (by simp [testList])
  have a3 := a (.sub (.v 4) (.v 3)) (by simp [testList])
  have a4 := a (.sub (.v 5) (.v 4)) (by simp [testList])
  have a5 := a (.sub (.v 6) (.v 5)) (by simp [testList])
  have a6 := a (.sub (.v 7) (.v 6)) (by simp [testList])
  have a7 := a (.sub (.v 8) (.v 7)) (by simp [testList])
  have a8 := a (.v 9) (by simp [testList])
  have a9 := a (.v 10) (by simp [testList])
  have a10 := a (.v 11) (by simp [testList])
  have a11 := a (.v 12) (by simp [testList])
  have a12 := a (.v 13) (by simp [testList])
  have a13 := a (.v 14) (by simp [testList])
  have a14 := a (.v 15) (by simp [testList])
  have a15 := a (.v 16) (by simp [testList])
  have a16 := a (.v 17) (by simp [testList])
  have a17 := a (.sub (.v 5) (.v 0)) (by simp [testList])
  have a18 := a (.sub (.v 8) (.v 1)) (by simp [testList])
  have a19 := a (.sub (.c 1 1) (.v 2)) (by simp [testList])
  have a20 := a (.sub (.v 7) (.v 3)) (by simp [testList])
  have a21 := a (.sub (.v 6) (.v 4)) (by simp [testList])
  have a22 := a (.sub (.v 5) (.v 1)) (by simp [testList])
  have a23 := a (.v 6) (by simp [testList])
  have a24 := a (.sub (.v 7) (.v 0)) (by simp [testList])
  have a25 := a (.sub (.v 8) (.v 2)) (by simp [testList])
  have a26 := a (.sub (.v 1) (.add (.mul (.v 1) (.v 1)) (.mul (.v 10) (.v 10)))) (by simp [testList])
  have a27 := a (.sub (.v 3) (.add (.mul (.v 3) (.v 3)) (.mul (.v 12) (.v 12)))) (by simp [testList])
  have a28 := a (.sub (.v 4) (.add (.mul (.v 4) (.v 4)) (.mul (.v 13) (.v 13)))) (by simp [testList])
  have a29 := a (.sub (.v 5) (.add (.mul (.v 5) (.v 5)) (.mul (.v 14) (.v 14)))) (by simp [testList])
  have a30 := a (.sub (.v 7) (.add (.mul (.v 7) (.v 7)) (.mul (.v 16) (.v 16)))) (by simp [testList])
  have a31 := a (.sub (.c 1 2) (.v 4)) (by simp [testList])
  have a32 := a (.sub (.v 5) (.c 1 2)) (by simp [testList])
  simp only [IE.ev] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32
  unfold Signs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | linarith | nlinarith

end YantraCert.V4
