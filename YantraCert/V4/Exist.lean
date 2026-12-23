module

public import YantraCert.V4.Fig
public import YantraCert.V4.CheckK
public import YantraCert.V4.CheckD
public import YantraCert.V4.SlopeK
public import YantraCert.V4.SlopeD
public import YantraCert.Main

@[expose] public section

set_option maxHeartbeats 4000000

/-!
# The two figures in their boxes

`existsK`: a figure in the box of `dataK` meets Huet's conditions, Kulaichev's (a)–(d) and admissibility; by
`kulaichev_unique` every such figure is that one (`inboxK`). `existsD`: a figure in the box of `dataD` meets Huet's conditions,
Kulaichev's (b), (c), (d), DICTO's Cleo-Antonius condition and admissibility.
-/

namespace YantraCert.V4
open YantraCert.Y

/-- `2/φ³ = 2√5 - 4` -/
lemma two_div_phi_cube : 2 / Real.goldenRatio ^ 3 = 2 * Real.sqrt 5 - 4 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : Real.goldenRatio ^ 3 = 2 + Real.sqrt 5 := by
    unfold Real.goldenRatio; linear_combination ((Real.sqrt 5 + 3) / 8) * h5
  rw [hp, div_eq_iff (by positivity)]
  linear_combination (-2) * h5

/-- (d) from (d) squared and the signs -/
lemma d_of_sq (A W E Q : ℝ) (hA : 0 < A) (hW : 0 < W) (hE : 0 < E) (hQ : 0 < Q) (h : A ^ 2 * Q = W ^ 2 * E ^ 2) :
    A = W * E / Real.sqrt Q := by
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have e : A * Real.sqrt Q = W * E := by
    have h1 : (A * Real.sqrt Q) ^ 2 = (W * E) ^ 2 := by rw [mul_pow, hsq, h, mul_pow]
    have p1 : 0 < A * Real.sqrt Q := mul_pos hA hs
    have p2 : 0 < W * E := mul_pos hW hE
    nlinarith [h1, p1, p2]
  rw [eq_div_iff hs.ne', e]

section
variable (x : Fin 18 → ℝ)

/-- the equations 14, 15, 16 (common to both systems) as reals -/
lemma eqs_bcd (h : ∀ k : Fin 18, k.val < 17 → (FeK k).ev (env1 x) = 0) :
    env1 x 9 ^ 2 + env1 x 0 ^ 2 - env1 x 0 = 0 ∧ env1 x 17 ^ 2 + env1 x 8 ^ 2 - env1 x 8 = 0 ∧
    (1 / 2 - env1 x 4) ^ 2 * ((env1 x 5 - env1 x 0) ^ 2 + env1 x 9 ^ 2) = env1 x 9 ^ 2 * (env1 x 5 - 1 / 2) ^ 2 ∧
    env1 x 11 ^ 2 + env1 x 2 ^ 2 - env1 x 2 = 0 ∧ env1 x 15 ^ 2 + env1 x 6 ^ 2 - env1 x 6 = 0 := by
  have e14 := h ⟨14, by decide⟩ (by decide); have e15 := h ⟨15, by decide⟩ (by decide); have e16 := h ⟨16, by decide⟩ (by decide)
  have e0 := h ⟨0, by decide⟩ (by decide); have e1 := h ⟨1, by decide⟩ (by decide)
  simp only [FeK, FeLK, List.getD_cons_zero, List.getD_cons_succ, IE.ev, Fin.val_mk] at e14 e15 e16 e0 e1
  norm_num at e14 e15 e16 e0 e1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e14
  · linear_combination e15
  · linear_combination e16
  · linear_combination e0
  · linear_combination e1

lemma bcd_of (hs : Signs x) (h : ∀ k : Fin 18, k.val < 17 → (FeK k).ev (env1 x) = 0) : (mk x).KulaichevBCD := by
  obtain ⟨e14, e15, e16, -, -⟩ := eqs_bcd x h
  unfold Signs at hs
  obtain ⟨-, -, -, -, -, -, -, -, w0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d1, d2⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [mk, OnCircle, Fin.val_zero]; norm_num; linear_combination e14
  · simp only [mk, OnCircle]; norm_num; linear_combination e15
  · simp only [mk]; norm_num; exact d1
  · simp only [mk, Matrix.cons_val_zero]; exact d2
  · simp only [mk, Matrix.cons_val_zero, Fin.val_zero]; norm_num
    apply d_of_sq _ _ _ _ (by linarith) w0 (by linarith) (by positivity)
    linear_combination e16

lemma adm_of (hs : Signs x) (h : ∀ k : Fin 18, k.val < 17 → (FeK k).ev (env1 x) = 0) : (mk x).Admissible := by
  obtain ⟨e14, e15, -, e0, e1⟩ := eqs_bcd x h
  unfold Signs at hs
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3, w4, w5, w6, w7, w8, p0, p1, p2, p3, p4, p5, p6, p7, p8,
    c1, c3, c4, c5, c7, -, -⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [mk] <;> linarith
  · intro i; fin_cases i <;> simp [mk] <;> linarith
  · intro i hi; fin_cases i <;> simp [mk] at hi ⊢ <;> linarith
  · intro i hi; fin_cases i <;> simp [mk] at hi ⊢ <;> linarith
  · intro i; fin_cases i <;> simp [mk, InDisc] <;> nlinarith

end

/-- **Kulaichev's yantra in its box** -/
theorem existsK : ∃ x, RBox dataK.c dataK.r x ∧ (mk x).Huet ∧ (mk x).Kulaichev ∧ (mk x).Admissible := by
  obtain ⟨x, hx, h0⟩ := kraw_exists FeK SeK dataK slopeK checkK
  have hs := signs_of dataK x hx (by decide +kernel)
  refine ⟨x, hx, huet_of x (fun k _ => h0 k), ?_, adm_of x hs (fun k _ => h0 k)⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := bcd_of x hs (fun k _ => h0 k)
  obtain ⟨-, -, -, e0, e1⟩ := eqs_bcd x (fun k _ => h0 k)
  have e17 := h0 ⟨17, by decide⟩
  simp only [FeK, FeLK, List.getD_cons_zero, List.getD_cons_succ, IE.ev, Fin.val_mk] at e17
  norm_num at e17
  have hs' := hs; unfold Signs at hs'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w2, -, -, -, w6, -, -, -⟩ := hs'
  refine ⟨⟨?_, ?_⟩, b1, b2, b3, b4, b5⟩
  · simp only [mk]; norm_num; linarith
  · simp only [mk]; norm_num
    have hb : env1 x 6 = 1 - env1 x 2 := by linarith
    have hsq : env1 x 11 ^ 2 = env1 x 15 ^ 2 := by rw [hb] at e1; nlinarith
    nlinarith [hsq]

/-- every figure with Huet's conditions, Kulaichev's (a)–(d) and admissibility lies in the box of `dataK` -/
theorem inboxK (y : Yantra) (h : y.Huet ∧ y.Kulaichev ∧ y.Admissible) : ∃ x, RBox dataK.c dataK.r x ∧ y = mk x := by
  obtain ⟨x, hx, hk⟩ := existsK
  obtain ⟨z, -, hu⟩ := kulaichev_unique
  exact ⟨x, hx, (hu y h).trans (hu (mk x) hk).symm⟩

/-- **the DICTO Yantra in its box** -/
theorem existsD : ∃ x, RBox dataD.c dataD.r x ∧ (mk x).Huet ∧ (mk x).KulaichevBCD ∧ (mk x).CleoAntonius ∧
    (mk x).Admissible := by
  obtain ⟨x, hx, h0⟩ := kraw_exists FeD SeD dataD slopeD checkD
  have hs := signs_of dataD x hx (by decide +kernel)
  have hK : ∀ k : Fin 18, k.val < 17 → (FeK k).ev (env1 x) = 0 := fun k hk => by rw [← FeD_eq k hk]; exact h0 k
  refine ⟨x, hx, huet_of x (fun k hk => hK k (by omega)), bcd_of x hs hK, ?_, adm_of x hs hK⟩
  have e17 := h0 ⟨17, by decide⟩
  simp only [FeD, FeLD, List.getD_cons_zero, List.getD_cons_succ, IE.ev, Fin.val_mk, env1_99] at e17
  norm_num at e17
  have hs' := hs; unfold Signs at hs'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb2, -, -, -, p6, -, -, -, -, -, -, -, -, -⟩ := hs'
  unfold Yantra.CleoAntonius
  rw [two_div_phi_cube]
  simp only [mk]; norm_num
  have h6 : env1 x 6 ≠ 0 := p6.ne'
  have h2 : 1 - env1 x 2 ≠ 0 := by linarith
  field_simp
  linear_combination e17

end YantraCert.V4
