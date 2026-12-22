module

public import YantraCert.Other.ExistFinal
public import YantraCert.Other.Unique
public import YantraCert.Main

@[expose] public section

/-!
# The other real solution of Kulaichev's equations (library form)

#103, Theorem 14: the equations of Kulaichev's yantra (Huet's conditions, (a)–(c) and (d) squared) have one other real
solution in the range of admissibility, at `w7/b7 = 0.66866…`, and it is not a Śrī Yantra. Existence: the figure `Y2.y2`,
rebuilt from the zero of `F~` in the small box of `KBox2` (`Other.ExistFinal`). Uniqueness in the box: `Y2.unique`
(`Other.Unique`). The failures of admissibility are read from the box.
-/

namespace YantraCert.Y

/-- Kulaichev's (d) implies its square -/
theorem kulaichevSq_of (y : Yantra) (h : y.Kulaichev) : y.KulaichevSq := by
  obtain ⟨ha, hb, hc, d5, d1, dd⟩ := h
  refine ⟨ha, hb, hc, ?_⟩
  set L := (y.a 0 - y.b 0) ^ 2 + y.w 0 ^ 2 with hL
  rcases (show 0 ≤ L by positivity).lt_or_eq with hL0 | hL0
  · have hs : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
    have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
    have e : (1 / 2 - y.b 4) * Real.sqrt L = y.w 0 * (y.a 0 - 1 / 2) := by rw [dd]; field_simp
    rw [← hs]; linear_combination (((1 / 2 - y.b 4) * Real.sqrt L) + y.w 0 * (y.a 0 - 1 / 2)) * e
  · rw [← hL0, Real.sqrt_zero, div_zero] at dd; linarith

/-- **the other real solution**: exactly one figure in the box `NearOther` meets Huet's conditions, Kulaichev's (a)–(c)
and (d) squared -/
theorem kulaichev_other : ∃! y : Yantra, y.Huet ∧ y.KulaichevSq ∧ y.NearOther :=
  ⟨Y2.y2, Y2.y2_ok, fun y' h' => Y2.unique y' Y2.y2 h' Y2.y2_ok⟩

/-- its slope `w7/b7` lies in the `u`-interval of the Krawczyk box of `KBox2` (width `2⁻²¹`) -/
theorem kulaichev_other_slope (y : Yantra) (h : y.Huet ∧ y.KulaichevSq ∧ y.NearOther) :
    (752839814785315 : ℝ) / 1125899906842624 ≤ y.w 6 / y.b 6 ∧
      y.w 6 / y.b 6 ≤ (752840351656227 : ℝ) / 1125899906842624 := Y2.slope y h

/-- **it is not a Śrī Yantra**, in the ways #103 lists: b4 > b5 and b6 > b7 (bases out of order), w5 < 0 and w6 < 0, t4's
apex above its base (t4 turned over), corners of t4 and t6 outside the disc, b5 > 1/2 (the centre is not inside the bindu,
so (d) itself fails); hence neither admissible nor Kulaichev's -/
theorem kulaichev_other_not_admissible (y : Yantra) (h : y.Huet ∧ y.KulaichevSq ∧ y.NearOther) :
    y.b 4 < y.b 3 ∧ y.b 6 < y.b 5 ∧ y.w 4 < 0 ∧ y.w 5 < 0 ∧ y.a 3 < y.b 3 ∧ ¬ InDisc (y.w 3) (y.b 3) ∧
      ¬ InDisc (y.w 5) (y.b 5) ∧ 1 / 2 < y.b 4 ∧ ¬ y.Admissible ∧ ¬ y.Kulaichev := by
  have F := Y2.facts_of y h.1 h.2.1 h.2.2
  have b3 := Y2.B3 F; have b4 := Y2.B4 F; have b5 := Y2.B5 F; have b6 := Y2.B6 F; have b7 := Y2.B7 F
  have w3 := Y2.WB3 F; have w4 := Y2.WB4 F; have w5 := Y2.WB5 F
  have a3 : y.a 3 = y.b 7 := F.a4
  refine ⟨by linarith [b3.1, b4.2], by linarith [b5.1, b6.2], by linarith [w4.2], by linarith [w5.2],
    by rw [a3]; linarith [b3.1, b7.2], ?_, ?_, by linarith [b4.1], ?_, ?_⟩
  · unfold InDisc; intro hd; nlinarith [b3.1, b3.2, w3.1, w3.2]
  · unfold InDisc; intro hd; nlinarith [b5.1, b5.2, w5.1, w5.2]
  · intro hA; have := hA.2.1 4; linarith [w4.2]
  · intro hK; have := hK.2.2.2.1; linarith [b4.1]

/-- **both real solutions**: Kulaichev's yantra (admissible) and the other solution (in the box `NearOther`) are two different
figures that meet Huet's conditions, Kulaichev's (a)–(c) and (d) squared -/
theorem kulaichev_two_solutions : ∃ y₁ y₂ : Yantra, y₁ ≠ y₂ ∧ (y₁.Huet ∧ y₁.KulaichevSq ∧ y₁.Admissible) ∧
    (y₂.Huet ∧ y₂.KulaichevSq ∧ y₂.NearOther) := by
  obtain ⟨y₁, h₁, -⟩ := kulaichev_unique
  obtain ⟨y₂, h₂, -⟩ := kulaichev_other
  refine ⟨y₁, y₂, ?_, ⟨h₁.1, kulaichevSq_of y₁ h₁.2.1, h₁.2.2⟩, h₂⟩
  intro e
  have hw := h₁.2.2.2.1 4
  have hn := (kulaichev_other_not_admissible y₂ h₂).2.2.1
  rw [e] at hw; linarith

end YantraCert.Y
