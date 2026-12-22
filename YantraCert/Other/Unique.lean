module

public import YantraCert.Other.Glue
public import YantraCert.Other.KBox
public import YantraCert.Unique4

@[expose] public section

/-!
# Uniqueness near the other real solution

`unique`: two figures that satisfy Huet's conditions, Kulaichev's (a)–(c), (d) squared and lie in the box `NearOther` are
equal. Their main-chart points lie in the Krawczyk box `X` of `KBox2` (`pt_in_X`: `u`, `τ`, `ρ` follow from the base depths and
half-widths to `10⁻⁸`) and are zeros of `G~, H~, D~` (`fm_*`), so they coincide (`KBox2.unique_X`); the point fixes
`(u, t, S)`, and every coordinate is a named quantity, hence the stored fraction (`invs`), as in `Unique4`.
-/

namespace YantraCert.Y2
open YantraCert YantraCert.Deriv
open YantraCert.Y (Yantra V tau rho pt V3_eq)

lemma inbox_of {x : Fin 3 → ℝ} (h : ∀ j, (KBox2.LX j : ℝ) / KBox2.QX ≤ x j ∧ x j ≤ (KBox2.HX j : ℝ) / KBox2.QX) :
    InBox KBox2.cX KBox2.rX x := by
  intro j; have := h j; rw [abs_le]; simp only [KBox2.cX, KBox2.rX]; constructor <;> linarith [this.1, this.2]

section
variable {y : Yantra} (F : Facts y)
include F

lemma t_bounds : (0.1260001217 : ℝ) ≤ y.b 0 / y.w 0 ∧ y.b 0 / y.w 0 ≤ 0.1260001236 := by
  have hb := B0 F; have hw := WB0 F; have h0 : 0 < y.w 0 := by linarith [hw.1]
  constructor
  · rw [le_div_iff₀ h0]; linarith [hb.1, hb.2, hw.1, hw.2]
  · rw [div_le_iff₀ h0]; linarith [hb.1, hb.2, hw.1, hw.2]

lemma tau_bounds : (0.188437794 : ℝ) ≤ tau y ∧ tau y ≤ 0.188437798 := by
  have hu := u_bounds F; have ht := t_bounds F
  have hu0 : 0 < y.w 6 / y.b 6 := upos F
  have e : tau y = (y.b 0 / y.w 0) / (y.w 6 / y.b 6) := rfl
  rw [e]
  constructor
  · rw [le_div_iff₀ hu0]; linarith [hu.1, hu.2, ht.1, ht.2]
  · rw [div_le_iff₀ hu0]; linarith [hu.1, hu.2, ht.1, ht.2]

lemma rho_bounds : (2.780805977 : ℝ) ≤ rho y ∧ rho y ≤ 2.780805989 := by
  have hu := u_bounds F; have h6 := B6 F; have h8 := B8 F
  have e : rho y = (y.b 8 - y.b 6) / ((1 - y.w 6 / y.b 6) * (1 - y.b 6)) := rfl
  rw [e]
  set u := y.w 6 / y.b 6
  have a1 : 0 < 1 - u := by linarith [hu.2]
  have a2 : 0 < 1 - y.b 6 := by linarith [h6.2]
  have hD : 0 < (1 - u) * (1 - y.b 6) := mul_pos a1 a2
  have dl : (1 - 0.6686563157) * (1 - 0.691036641436) ≤ (1 - u) * (1 - y.b 6) :=
    mul_le_mul (by linarith [hu.2]) (by linarith [h6.2]) (by norm_num) a1.le
  have dh : (1 - u) * (1 - y.b 6) ≤ (1 - 0.6686563151) * (1 - 0.691036641236) :=
    mul_le_mul (by linarith [hu.1]) (by linarith [h6.1]) a2.le (by norm_num)
  constructor
  · rw [le_div_iff₀ hD]; nlinarith [h6.1, h6.2, h8.1, h8.2]
  · rw [div_le_iff₀ hD]; nlinarith [h6.1, h6.2, h8.1, h8.2]

/-- the main-chart point of every figure in the box lies in the Krawczyk box `X` of `KBox2` -/
theorem pt_in_X : ∀ j, (KBox2.LX j : ℝ) / KBox2.QX ≤ pt y j ∧ pt y j ≤ (KBox2.HX j : ℝ) / KBox2.QX := by
  have hu := u_bounds F; have ht := tau_bounds F; have hr := rho_bounds F
  intro j; fin_cases j
  · show (KBox2.LX 0 : ℝ) / KBox2.QX ≤ y.w 6 / y.b 6 ∧ y.w 6 / y.b 6 ≤ (KBox2.HX 0 : ℝ) / KBox2.QX
    simp only [KBox2.LX, KBox2.HX, KBox2.QX]; norm_num; constructor <;> linarith [hu.1, hu.2]
  · show (KBox2.LX 1 : ℝ) / KBox2.QX ≤ tau y ∧ tau y ≤ (KBox2.HX 1 : ℝ) / KBox2.QX
    simp only [KBox2.LX, KBox2.HX, KBox2.QX]; norm_num; constructor <;> linarith [ht.1, ht.2]
  · show (KBox2.LX 2 : ℝ) / KBox2.QX ≤ rho y ∧ rho y ≤ (KBox2.HX 2 : ℝ) / KBox2.QX
    simp only [KBox2.LX, KBox2.HX, KBox2.QX]; norm_num; constructor <;> linarith [hr.1, hr.2]

lemma kbox_zero : ∀ k, KBox.F k (pt y) = 0 := by
  intro k
  have e0 : (pt y) 0 = V y 0 := rfl
  have e1 : (pt y) 1 = tau y := rfl
  have e2 : (pt y) 2 = rho y := rfl
  fin_cases k
  · show KBox.P0.eval _ _ _ = 0
    rw [← ZP.eval_ofSP, ZP.eq_of_eqv KKBox.k0, e0, e1, e2]; exact fm_G F
  · show KBox.P1.eval _ _ _ = 0
    rw [← ZP.eval_ofSP, ZP.eq_of_eqv KKBox.k1, e0, e1, e2]; exact fm_H1 F
  · show KBox.P2.eval _ _ _ = 0
    rw [← ZP.eval_ofSP, ZP.eq_of_eqv KKBox.k2, e0, e1, e2]; exact fm_D F

/-- `S` from the main-chart point -/
lemma S_of : V y 2 = (1 + rho y * (1 - V y 0) * V y 0 ^ 2) / (1 + V y 0 ^ 2) := by
  have h3 := s3 F; have hu1 := u_lt1 F
  have hR : V y 3 < 1 := by rw [V3_eq]; linarith [(B6 F).2]
  have hden : (1 - V y 0) * (1 - V y 3) ≠ 0 := by apply mul_ne_zero <;> linarith
  have hr : rho y * ((1 - V y 0) * (1 - V y 3)) = V y 2 - V y 3 := div_mul_cancel₀ _ hden
  rw [eq_div_iff (by positivity)]
  linear_combination -(1 + V y 0 ^ 2) * hr - (rho y * (1 - V y 0) - 1) * h3

lemma t_of : V y 1 = V y 0 * tau y := by unfold tau; field_simp [(u_pos F).ne']

end

theorem V_eq_of_pt {y y' : Yantra} (F : Facts y) (F' : Facts y') (h : pt y = pt y') : ∀ i < 27, V y i = V y' i := by
  have e0 : V y 0 = V y' 0 := congrFun h 0
  have e1 : tau y = tau y' := congrFun h 1
  have e2 : rho y = rho y' := congrFun h 2
  have et : V y 1 = V y' 1 := by rw [t_of F, t_of F', e0, e1]
  have eS : V y 2 = V y' 2 := by rw [S_of F, S_of F', e0, e2]
  intro i hi
  obtain ⟨a1, a2⟩ := invs F i hi
  obtain ⟨b1, b2⟩ := invs F' i hi
  rw [e0, et, eS] at a1 a2
  rw [eq_div_of_mul_eq a2 a1, eq_div_of_mul_eq b2 b1]

theorem y_eq_of_V {y y' : Yantra} (F : Facts y) (F' : Facts y') (h : ∀ i < 27, V y i = V y' i) : y = y' := by
  have hb : y.b = y'.b := by
    funext i; fin_cases i
    · exact h 6 (by norm_num)
    · exact h 17 (by norm_num)
    · exact h 4 (by norm_num)
    · exact h 18 (by norm_num)
    · exact h 20 (by norm_num)
    · exact h 12 (by norm_num)
    · exact h 3 (by norm_num)
    · exact h 14 (by norm_num)
    · exact h 2 (by norm_num)
  have hw : y.w = y'.w := by
    funext i; fin_cases i
    · exact h 7 (by norm_num)
    · exact h 22 (by norm_num)
    · show y.w 2 = y'.w 2; rw [F.kw, F'.kw]; exact h 5 (by norm_num)
    · exact h 23 (by norm_num)
    · exact h 21 (by norm_num)
    · exact h 16 (by norm_num)
    · exact h 5 (by norm_num)
    · exact h 24 (by norm_num)
    · exact h 10 (by norm_num)
  have ha : y.a = y'.a := by
    funext i; fin_cases i
    · show y.a 0 = y'.a 0; rw [F.a1, F'.a1, hb]
    · show y.a 1 = y'.a 1; rw [F.a2, F'.a2, hb]
    · show y.a 2 = y'.a 2; rw [F.a3, F'.a3]
    · show y.a 3 = y'.a 3; rw [F.a4, F'.a4, hb]
    · show y.a 4 = y'.a 4; rw [F.a5, F'.a5, hb]
    · show y.a 5 = y'.a 5; rw [F.a6, F'.a6, hb]
    · show y.a 6 = y'.a 6; rw [F.a7, F'.a7]
    · show y.a 7 = y'.a 7; rw [F.a8, F'.a8, hb]
    · show y.a 8 = y'.a 8; rw [F.a9, F'.a9, hb]
  cases y; cases y'; simp_all

/-- **uniqueness** in the box `NearOther` -/
theorem unique (y y' : Yantra) (h : y.Huet ∧ y.KulaichevSq ∧ y.NearOther)
    (h' : y'.Huet ∧ y'.KulaichevSq ∧ y'.NearOther) : y = y' := by
  have F := facts_of y h.1 h.2.1 h.2.2
  have F' := facts_of y' h'.1 h'.2.1 h'.2.2
  have hp := KBox2.unique_X (pt y) (pt y') (inbox_of (pt_in_X F)) (inbox_of (pt_in_X F')) (kbox_zero F) (kbox_zero F')
  exact y_eq_of_V F F' (V_eq_of_pt F F' hp)

/-- the slope `w7/b7` of a figure in the box lies in the `u`-interval of the Krawczyk box `X` of `KBox2` -/
theorem slope (y : Yantra) (h : y.Huet ∧ y.KulaichevSq ∧ y.NearOther) :
    (752839814785315 : ℝ) / 1125899906842624 ≤ y.w 6 / y.b 6 ∧
      y.w 6 / y.b 6 ≤ (752840351656227 : ℝ) / 1125899906842624 := by
  have F := facts_of y h.1 h.2.1 h.2.2
  have := pt_in_X F 0
  simp only [KBox2.LX, KBox2.HX, KBox2.QX] at this
  change _ ≤ y.w 6 / y.b 6 ∧ y.w 6 / y.b 6 ≤ _ at this
  constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]

end YantraCert.Y2
