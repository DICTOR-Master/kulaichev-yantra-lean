module

public import YantraCert.Other.Defs
public import YantraCert.Geom

@[expose] public section

/-!
# The construction is forced near the other real solution

As `Geom`, with admissibility replaced by the box `NearOther` and Kulaichev's (d) by its square (`KulaichevSq`): from Huet's
conditions, (a)–(c), (d) squared and the box, every divisor of the construction of `Geom` is nonzero (each base depth and
half-width is known to `10⁻¹⁰`), so every coordinate is fixed by `u = w7/b7`, `t = b1/w1` and `S = b9` exactly as there.
`Facts` collects the conditions; the step lemmas of `Other.GeomSteps` consume them in the same form as `Geom.Facts`.
-/

namespace YantraCert.Y2
open YantraCert
open YantraCert.Y (Yantra V conc_eq otherB otherW OnCircle InDisc)

/-- the conditions, unpacked -/
structure Facts (y : Yantra) : Prop where
  a3 : y.a 2 = 1
  a7 : y.a 6 = 0
  c3 : y.w 2 ^ 2 + y.b 2 ^ 2 - y.b 2 = 0
  c7 : y.w 6 ^ 2 + y.b 6 ^ 2 - y.b 6 = 0
  a8 : y.a 7 = y.b 0
  a6 : y.a 5 = y.b 1
  a9 : y.a 8 = y.b 2
  a1 : y.a 0 = y.b 5
  a5 : y.a 4 = y.b 6
  a4 : y.a 3 = y.b 7
  a2 : y.a 1 = y.b 8
  m127 : y.w 0 * (y.b 1 - y.a 0) * (y.b 6 - y.a 6) = y.w 6 * (y.b 1 - y.a 6) * (y.b 0 - y.a 0)
  m237 : y.w 1 * (y.b 2 - y.a 1) * (y.b 6 - y.a 6) = y.w 6 * (y.b 2 - y.a 6) * (y.b 1 - y.a 1)
  m138 : y.w 0 * (y.b 2 - y.a 0) * (y.b 7 - y.a 7) = y.w 7 * (y.b 2 - y.a 7) * (y.b 0 - y.a 0)
  m146 : y.w 0 * (y.b 3 - y.a 0) * (y.b 5 - y.a 5) = y.w 5 * (y.b 3 - y.a 5) * (y.b 0 - y.a 0)
  m159 : y.w 0 * (y.b 4 - y.a 0) * (y.b 8 - y.a 8) = y.w 8 * (y.b 4 - y.a 8) * (y.b 0 - y.a 0)
  m469 : y.w 3 * (y.b 5 - y.a 3) * (y.b 8 - y.a 8) = y.w 8 * (y.b 5 - y.a 8) * (y.b 3 - y.a 3)
  m279 : y.w 1 * (y.b 6 - y.a 1) * (y.b 8 - y.a 8) = y.w 8 * (y.b 6 - y.a 8) * (y.b 1 - y.a 1)
  m378 : y.w 2 * (y.b 6 - y.a 2) * (y.b 7 - y.a 7) = y.w 7 * (y.b 6 - y.a 7) * (y.b 2 - y.a 2)
  m389 : y.w 2 * (y.b 7 - y.a 2) * (y.b 8 - y.a 8) = y.w 8 * (y.b 7 - y.a 8) * (y.b 2 - y.a 2)
  t448 : y.w 3 * (y.b 3 - y.a 3) * (y.b 7 - y.a 7) = y.w 7 * (y.b 3 - y.a 7) * (y.b 3 - y.a 3)
  t556 : y.w 4 * (y.b 4 - y.a 4) * (y.b 5 - y.a 5) = y.w 5 * (y.b 4 - y.a 5) * (y.b 4 - y.a 4)
  t266 : y.w 1 * (y.b 5 - y.a 1) * (y.b 5 - y.a 5) = y.w 5 * (y.b 5 - y.a 5) * (y.b 1 - y.a 1)
  ka : y.a 2 - y.b 2 = y.b 6 - y.a 6
  kw : y.w 2 = y.w 6
  c1 : y.w 0 ^ 2 + y.b 0 ^ 2 - y.b 0 = 0
  c9 : y.w 8 ^ 2 + y.b 8 ^ 2 - y.b 8 = 0
  dsq : (1 / 2 - y.b 4) ^ 2 * ((y.a 0 - y.b 0) ^ 2 + y.w 0 ^ 2) = y.w 0 ^ 2 * (y.a 0 - 1 / 2) ^ 2
  nb : ∀ i, |y.b i - otherB i| ≤ 1 / 10 ^ 10
  nw : ∀ i, |y.w i - otherW i| ≤ 1 / 10 ^ 10


theorem facts_of (y : Yantra) (hH : y.Huet) (hK : y.KulaichevSq) (hN : y.NearOther) : Facts y := by
  obtain ⟨a3, a7, c3, c7, a8, a6, a9, a1, a5, a4, a2, m127, m237, m138, m146, m159, m469, m279, m378, m389, t448, t556,
    t266⟩ := hH
  obtain ⟨⟨ka, kw⟩, c1, c9, dsq⟩ := hK
  have nb : ∀ i, |y.b i - otherB i| ≤ 1 / 10 ^ 10 := fun i => (hN i).1
  have nw : ∀ i, |y.w i - otherW i| ≤ 1 / 10 ^ 10 := fun i => (hN i).2
  have W : ∀ i, y.w i ≠ 0 := by
    intro i h
    have hi := nw i
    rw [h] at hi
    fin_cases i <;> norm_num [otherW, abs_le] at hi
  exact ⟨a3, a7, by simpa [OnCircle] using c3, by simpa [OnCircle] using c7, a8, a6, a9, a1, a5, a4, a2,
    conc_eq y 0 1 6 m127 (W 1), conc_eq y 1 2 6 m237 (W 2), conc_eq y 0 2 7 m138 (W 2), conc_eq y 0 3 5 m146 (W 3),
    conc_eq y 0 4 8 m159 (W 4), conc_eq y 3 5 8 m469 (W 5), conc_eq y 1 6 8 m279 (W 6), conc_eq y 2 6 7 m378 (W 6),
    conc_eq y 2 7 8 m389 (W 7), conc_eq y 3 3 7 t448 (W 3), conc_eq y 4 4 5 t556 (W 4), conc_eq y 1 5 5 t266 (W 5),
    ka, kw, by simpa [OnCircle] using c1, by simpa [OnCircle] using c9, dsq, nb, nw⟩

section
variable {y : Yantra} (F : Facts y)
include F

/-! The base depths and half-widths, each to `10⁻¹⁰`. -/

lemma B0 : (0.015627921439 : ℝ) ≤ y.b 0 ∧ y.b 0 ≤ 0.015627921639 := by
  have h := F.nb 0
  rw [show otherB 0 = 0.015627921539 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B1 : (0.160204799224 : ℝ) ≤ y.b 1 ∧ y.b 1 ≤ 0.160204799424 := by
  have h := F.nb 1
  rw [show otherB 1 = 0.160204799324 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B2 : (0.308963358564 : ℝ) ≤ y.b 2 ∧ y.b 2 ≤ 0.308963358764 := by
  have h := F.nb 2
  rw [show otherB 2 = 0.308963358664 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B3 : (1.451016852798 : ℝ) ≤ y.b 3 ∧ y.b 3 ≤ 1.451016852998 := by
  have h := F.nb 3
  rw [show otherB 3 = 1.451016852898 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B4 : (0.566924890958 : ℝ) ≤ y.b 4 ∧ y.b 4 ≤ 0.566924891158 := by
  have h := F.nb 4
  rw [show otherB 4 = 0.566924891058 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B5 : (1.076125892575 : ℝ) ≤ y.b 5 ∧ y.b 5 ≤ 1.076125892775 := by
  have h := F.nb 5
  rw [show otherB 5 = 1.076125892675 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B6 : (0.691036641236 : ℝ) ≤ y.b 6 ∧ y.b 6 ≤ 0.691036641436 := by
  have h := F.nb 6
  rw [show otherB 6 = 0.691036641336 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B7 : (0.822644280279 : ℝ) ≤ y.b 7 ∧ y.b 7 ≤ 0.822644280479 := by
  have h := F.nb 7
  rw [show otherB 7 = 0.822644280379 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma B8 : (0.975716252513 : ℝ) ≤ y.b 8 ∧ y.b 8 ≤ 0.975716252713 := by
  have h := F.nb 8
  rw [show otherB 8 = 0.975716252613 from by first | rfl | simp [otherB]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB0 : (0.124031002505 : ℝ) ≤ y.w 0 ∧ y.w 0 ≤ 0.124031002705 := by
  have h := F.nw 0
  rw [show otherW 0 = 0.124031002605 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB1 : (0.252682452622 : ℝ) ≤ y.w 1 ∧ y.w 1 ≤ 0.252682452822 := by
  have h := F.nw 1
  rw [show otherW 1 = 0.252682452722 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB2 : (0.462066014304 : ℝ) ≤ y.w 2 ∧ y.w 2 ≤ 0.462066014504 := by
  have h := F.nw 2
  rw [show otherW 2 = 0.462066014404 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB3 : (0.439048864220 : ℝ) ≤ y.w 3 ∧ y.w 3 ≤ 0.439048864420 := by
  have h := F.nw 3
  rw [show otherW 3 = 0.43904886432 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB4 : (-0.013815226148 : ℝ) ≤ y.w 4 ∧ y.w 4 ≤ -0.013815225948 := by
  have h := F.nw 4
  rw [show otherW 4 = -0.013815226048 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB5 : (-0.031111462760 : ℝ) ≤ y.w 5 ∧ y.w 5 ≤ -0.031111462560 := by
  have h := F.nw 5
  rw [show otherW 5 = -0.03111146266 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB6 : (0.462066014304 : ℝ) ≤ y.w 6 ∧ y.w 6 ≤ 0.462066014504 := by
  have h := F.nw 6
  rw [show otherW 6 = 0.462066014404 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB7 : (0.246845721011 : ℝ) ≤ y.w 7 ∧ y.w 7 ≤ 0.246845721211 := by
  have h := F.nw 7
  rw [show otherW 7 = 0.246845721111 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
lemma WB8 : (0.153928707425 : ℝ) ≤ y.w 8 ∧ y.w 8 ≤ 0.153928707625 := by
  have h := F.nw 8
  rw [show otherW 8 = 0.153928707525 from by first | rfl | simp [otherW]] at h
  rw [abs_le] at h; constructor <;> linarith [h.1, h.2]

lemma b6pos : 0 < y.b 6 := by linarith [(B6 F).1]
lemma nz_b6 : y.b 6 ≠ 0 := (b6pos F).ne'
lemma nz_w0 : y.w 0 ≠ 0 := by have := (WB0 F).1; intro h; linarith
lemma nz_b8_b1 : y.b 8 - y.b 1 ≠ 0 := by
  have h1 := B8 F; have h2 := B1 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b8_b2 : y.b 8 - y.b 2 ≠ 0 := by
  have h1 := B8 F; have h2 := B2 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b7_b0 : y.b 7 - y.b 0 ≠ 0 := by
  have h1 := B7 F; have h2 := B0 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b5_b0 : y.b 5 - y.b 0 ≠ 0 := by
  have h1 := B5 F; have h2 := B0 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b7_b3 : y.b 7 - y.b 3 ≠ 0 := by
  have h1 := B7 F; have h2 := B3 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b5_b1 : y.b 5 - y.b 1 ≠ 0 := by
  have h1 := B5 F; have h2 := B1 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b6_b0 : y.b 6 - y.b 0 ≠ 0 := by
  have h1 := B6 F; have h2 := B0 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b4_b6 : y.b 4 - y.b 6 ≠ 0 := by
  have h1 := B4 F; have h2 := B6 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b3_b7 : y.b 3 - y.b 7 ≠ 0 := by
  have h1 := B3 F; have h2 := B7 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b5_b8 : y.b 5 - y.b 8 ≠ 0 := by
  have h1 := B5 F; have h2 := B8 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b2_b0 : y.b 2 - y.b 0 ≠ 0 := by
  have h1 := B2 F; have h2 := B0 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b6_b2 : y.b 6 - y.b 2 ≠ 0 := by
  have h1 := B6 F; have h2 := B2 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]
lemma nz_b7_b5 : y.b 7 - y.b 5 ≠ 0 := by
  have h1 := B7 F; have h2 := B5 F; intro h; linarith [h1.1, h1.2, h2.1, h2.2]

lemma P_eq : y.b 2 = 1 - y.b 6 := by have := F.ka; rw [F.a3, F.a7] at this; linarith

/-- `u = w7/b7` to `6 · 10⁻¹⁰` -/
lemma u_bounds : (0.6686563151 : ℝ) ≤ y.w 6 / y.b 6 ∧ y.w 6 / y.b 6 ≤ 0.6686563157 := by
  have hb := B6 F; have hw := WB6 F; have h6 := b6pos F
  constructor
  · rw [le_div_iff₀ h6]; linarith [hb.1, hb.2, hw.1, hw.2]
  · rw [div_le_iff₀ h6]; linarith [hb.1, hb.2, hw.1, hw.2]
lemma upos : 0 < y.w 6 / y.b 6 := by linarith [(u_bounds F).1]

/-- the hypotheses of the step certificates (`scripts/c6_geom_lean.py`), apexes substituted -/
lemma hyps_of :
    y.w 0 * (y.b 1 - y.b 5) * (y.b 6 - 0) = y.w 6 * (y.b 1 - 0) * (y.b 0 - y.b 5) ∧
    y.w 1 * (y.b 2 - y.b 8) * (y.b 6 - 0) = y.w 6 * (y.b 2 - 0) * (y.b 1 - y.b 8) ∧
    y.w 0 * (y.b 2 - y.b 5) * (y.b 7 - y.b 0) = y.w 7 * (y.b 2 - y.b 0) * (y.b 0 - y.b 5) ∧
    y.w 0 * (y.b 3 - y.b 5) * (y.b 5 - y.b 1) = y.w 5 * (y.b 3 - y.b 1) * (y.b 0 - y.b 5) ∧
    y.w 0 * (y.b 4 - y.b 5) * (y.b 8 - y.b 2) = y.w 8 * (y.b 4 - y.b 2) * (y.b 0 - y.b 5) ∧
    y.w 3 * (y.b 5 - y.b 7) * (y.b 8 - y.b 2) = y.w 8 * (y.b 5 - y.b 2) * (y.b 3 - y.b 7) ∧
    y.w 1 * (y.b 6 - y.b 8) * (y.b 8 - y.b 2) = y.w 8 * (y.b 6 - y.b 2) * (y.b 1 - y.b 8) ∧
    y.w 2 * (y.b 6 - 1) * (y.b 7 - y.b 0) = y.w 7 * (y.b 6 - y.b 0) * (y.b 2 - 1) ∧
    y.w 2 * (y.b 7 - 1) * (y.b 8 - y.b 2) = y.w 8 * (y.b 7 - y.b 2) * (y.b 2 - 1) ∧
    y.w 3 * (y.b 3 - y.b 7) * (y.b 7 - y.b 0) = y.w 7 * (y.b 3 - y.b 0) * (y.b 3 - y.b 7) ∧
    y.w 4 * (y.b 4 - y.b 6) * (y.b 5 - y.b 1) = y.w 5 * (y.b 4 - y.b 1) * (y.b 4 - y.b 6) ∧
    y.w 1 * (y.b 5 - y.b 8) * (y.b 5 - y.b 1) = y.w 5 * (y.b 5 - y.b 1) * (y.b 1 - y.b 8) ∧
    y.w 6 ^ 2 + y.b 6 ^ 2 - y.b 6 = 0 ∧ y.w 0 ^ 2 + y.b 0 ^ 2 - y.b 0 = 0 ∧ y.b 2 = 1 - y.b 6 ∧ y.w 2 = y.w 6 ∧
    y.w 6 / y.b 6 * y.b 6 = y.w 6 ∧ y.b 0 / y.w 0 * y.w 0 = y.b 0 ∧
    y.w 1 / (y.b 8 - y.b 1) * (y.b 8 - y.b 1) = y.w 1 ∧ y.w 8 / (y.b 8 - y.b 2) * (y.b 8 - y.b 2) = y.w 8 ∧
    y.w 7 / (y.b 7 - y.b 0) * (y.b 7 - y.b 0) = y.w 7 ∧ y.w 0 / (y.b 5 - y.b 0) * (y.b 5 - y.b 0) = y.w 0 ∧
    y.w 3 / (y.b 7 - y.b 3) * (y.b 7 - y.b 3) = y.w 3 ∧ y.w 5 / (y.b 5 - y.b 1) * (y.b 5 - y.b 1) = y.w 5 := by
  have m127 := F.m127; have m237 := F.m237; have m138 := F.m138; have m146 := F.m146; have m159 := F.m159
  have m469 := F.m469; have m279 := F.m279; have m378 := F.m378; have m389 := F.m389; have t448 := F.t448
  have t556 := F.t556; have t266 := F.t266
  simp only [F.a1, F.a2, F.a3, F.a4, F.a5, F.a6, F.a7, F.a8, F.a9] at m127 m237 m138 m146 m159 m469 m279 m378 m389 t448 t556 t266
  refine ⟨m127, m237, m138, m146, m159, m469, m279, m378, m389, t448, t556, t266, F.c7, F.c1, P_eq F, F.kw,
    div_mul_cancel₀ _ (nz_b6 F), div_mul_cancel₀ _ (nz_w0 F), div_mul_cancel₀ _ (nz_b8_b1 F), div_mul_cancel₀ _ (nz_b8_b2 F),
    div_mul_cancel₀ _ (nz_b7_b0 F), div_mul_cancel₀ _ (nz_b5_b0 F), div_mul_cancel₀ _ (nz_b7_b3 F),
    div_mul_cancel₀ _ (nz_b5_b1 F)⟩


end

end YantraCert.Y2
