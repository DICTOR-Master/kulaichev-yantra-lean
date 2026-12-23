module

public import YantraCert.V4.Fig

@[expose] public section

set_option maxHeartbeats 4000000

/-!
# Sandhis from sign certificates

Two sides `s`, `t` (from different triangles) cross at `P = p₁ + λ (p₂ - p₁)`, `λ = cross(q₁ - p₁, q₂ - q₁) / D`,
`D = cross(p₂ - p₁, q₂ - q₁)`. `PairOK s t` asks, by signs of polynomial expressions on the box: `0 < λ < 1`, `0 < μ < 1`,
and for every other side `r`, that `P` is off the line of `r` or beyond one end of `r` in one coordinate. Then `P` lies on
exactly the two sides `s` and `t` and is not a corner (`sandhi_of`). A list of such pairs gives that many distinct sandhis
(`sandhis_ne`).
-/

namespace YantraCert.V4
open YantraCert.Y

/-- the cross product of two vectors of the plane -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-! ## Geometry of two segments -/

lemma mem_seg_of (p q : ℝ × ℝ) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) : p + l • (q - p) ∈ segment ℝ p q := by
  rw [segment_eq_image']; exact ⟨l, ⟨h0, h1⟩, rfl⟩

lemma seg_param {p q z : ℝ × ℝ} (hz : z ∈ segment ℝ p q) : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ z = p + l • (q - p) := by
  rw [segment_eq_image'] at hz; obtain ⟨l, ⟨h0, h1⟩, rfl⟩ := hz; exact ⟨l, h0, h1, rfl⟩

lemma not_mem_seg_cross {p q z : ℝ × ℝ} (h : cross (q - p) (z - p) ≠ 0) : z ∉ segment ℝ p q := by
  intro hz; obtain ⟨l, -, -, rfl⟩ := seg_param hz
  apply h; simp [cross]; ring

lemma not_mem_seg_lt1 {p q z : ℝ × ℝ} (h1 : z.1 < p.1) (h2 : z.1 < q.1) : z ∉ segment ℝ p q := by
  intro hz; obtain ⟨l, h0, hl, rfl⟩ := seg_param hz
  simp at h1 h2
  have hq : q.1 - p.1 < 0 := by by_contra hc; push Not at hc; nlinarith [mul_nonneg h0 hc]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (le_of_lt (neg_pos.mpr hq))]
lemma not_mem_seg_gt1 {p q z : ℝ × ℝ} (h1 : p.1 < z.1) (h2 : q.1 < z.1) : z ∉ segment ℝ p q := by
  intro hz; obtain ⟨l, h0, hl, rfl⟩ := seg_param hz
  simp at h1 h2
  have hq : 0 < q.1 - p.1 := by by_contra hc; push Not at hc; nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨h0, hc⟩)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) hq.le]
lemma not_mem_seg_lt2 {p q z : ℝ × ℝ} (h1 : z.2 < p.2) (h2 : z.2 < q.2) : z ∉ segment ℝ p q := by
  intro hz; obtain ⟨l, h0, hl, rfl⟩ := seg_param hz
  simp at h1 h2
  have hq : q.2 - p.2 < 0 := by by_contra hc; push Not at hc; nlinarith [mul_nonneg h0 hc]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (le_of_lt (neg_pos.mpr hq))]
lemma not_mem_seg_gt2 {p q z : ℝ × ℝ} (h1 : p.2 < z.2) (h2 : q.2 < z.2) : z ∉ segment ℝ p q := by
  intro hz; obtain ⟨l, h0, hl, rfl⟩ := seg_param hz
  simp at h1 h2
  have hq : 0 < q.2 - p.2 := by by_contra hc; push Not at hc; nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨h0, hc⟩)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) hq.le]

/-- the crossing point of the lines through `p₁ p₂` and `q₁ q₂` -/
noncomputable def crossPt (p1 p2 q1 q2 : ℝ × ℝ) : ℝ × ℝ :=
  p1 + (cross (q1 - p1) (q2 - q1) / cross (p2 - p1) (q2 - q1)) • (p2 - p1)

lemma crossPt_other (p1 p2 q1 q2 : ℝ × ℝ) (hD : cross (p2 - p1) (q2 - q1) ≠ 0) :
    crossPt p1 p2 q1 q2 = q1 + (cross (q1 - p1) (p2 - p1) / cross (p2 - p1) (q2 - q1)) • (q2 - q1) := by
  unfold crossPt
  have hm := div_mul_cancel₀ (cross (q1 - p1) (p2 - p1)) hD
  generalize cross (q1 - p1) (p2 - p1) / cross (p2 - p1) (q2 - q1) = m at hm ⊢
  have hl := div_mul_cancel₀ (cross (q1 - p1) (q2 - q1)) hD
  generalize cross (q1 - p1) (q2 - q1) / cross (p2 - p1) (q2 - q1) = l at hl ⊢
  obtain ⟨a1, a2⟩ := p1; obtain ⟨b1, b2⟩ := p2; obtain ⟨c1, c2⟩ := q1; obtain ⟨d1, d2⟩ := q2
  simp only [cross, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hl hm hD ⊢
  constructor
  · apply mul_right_cancel₀ hD; linear_combination (b1 - a1) * hl - (d1 - c1) * hm
  · apply mul_right_cancel₀ hD; linear_combination (b2 - a2) * hl - (d2 - c2) * hm

lemma crossPt_cross (p1 p2 q1 q2 r1 r2 : ℝ × ℝ) (hD : cross (p2 - p1) (q2 - q1) ≠ 0) :
    cross (r2 - r1) (crossPt p1 p2 q1 q2 - r1) * cross (p2 - p1) (q2 - q1) =
      cross (r2 - r1) (p1 - r1) * cross (p2 - p1) (q2 - q1) + cross (r2 - r1) (p2 - p1) * cross (q1 - p1) (q2 - q1) := by
  unfold crossPt
  have hl := div_mul_cancel₀ (cross (q1 - p1) (q2 - q1)) hD
  generalize cross (q1 - p1) (q2 - q1) / cross (p2 - p1) (q2 - q1) = l at hl ⊢
  obtain ⟨a1, a2⟩ := p1; obtain ⟨b1, b2⟩ := p2; obtain ⟨c1, c2⟩ := q1; obtain ⟨d1, d2⟩ := q2
  obtain ⟨e1, e2⟩ := r1; obtain ⟨f1, f2⟩ := r2
  simp only [cross, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hl ⊢
  linear_combination ((f1 - e1) * (b2 - a2) - (f2 - e2) * (b1 - a1)) * hl

lemma crossPt_coord1 (p1 p2 q1 q2 : ℝ × ℝ) (hD : cross (p2 - p1) (q2 - q1) ≠ 0) :
    (crossPt p1 p2 q1 q2).1 * cross (p2 - p1) (q2 - q1) =
      p1.1 * cross (p2 - p1) (q2 - q1) + cross (q1 - p1) (q2 - q1) * (p2.1 - p1.1) := by
  unfold crossPt
  have hl := div_mul_cancel₀ (cross (q1 - p1) (q2 - q1)) hD
  generalize cross (q1 - p1) (q2 - q1) / cross (p2 - p1) (q2 - q1) = l at hl ⊢
  obtain ⟨a1, a2⟩ := p1; obtain ⟨b1, b2⟩ := p2; obtain ⟨c1, c2⟩ := q1; obtain ⟨d1, d2⟩ := q2
  simp only [cross, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hl ⊢
  linear_combination (b1 - a1) * hl
lemma crossPt_coord2 (p1 p2 q1 q2 : ℝ × ℝ) (hD : cross (p2 - p1) (q2 - q1) ≠ 0) :
    (crossPt p1 p2 q1 q2).2 * cross (p2 - p1) (q2 - q1) =
      p1.2 * cross (p2 - p1) (q2 - q1) + cross (q1 - p1) (q2 - q1) * (p2.2 - p1.2) := by
  unfold crossPt
  have hl := div_mul_cancel₀ (cross (q1 - p1) (q2 - q1)) hD
  generalize cross (q1 - p1) (q2 - q1) / cross (p2 - p1) (q2 - q1) = l at hl ⊢
  obtain ⟨a1, a2⟩ := p1; obtain ⟨b1, b2⟩ := p2; obtain ⟨c1, c2⟩ := q1; obtain ⟨d1, d2⟩ := q2
  simp only [cross, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hl ⊢
  linear_combination (b2 - a2) * hl

/-- sign of `z - c` from the sign of `(z D - c D) D` -/
lemma lt_of_mulD {z c D zD : ℝ} (hz : zD = z * D) (h : (zD - c * D) * D < 0) : z < c := by
  rw [hz] at h
  have : (z - c) * D ^ 2 < 0 := by nlinarith
  by_contra hc; push Not at hc
  nlinarith [sq_nonneg D]
lemma gt_of_mulD {z c D zD : ℝ} (hz : zD = z * D) (h : 0 < (zD - c * D) * D) : c < z := by
  rw [hz] at h
  have : 0 < (z - c) * D ^ 2 := by nlinarith
  by_contra hc; push Not at hc
  nlinarith [sq_nonneg D]

/-! ## Expression trees of the figure -/

/-- points as pairs of expressions -/
abbrev PT := IE × IE

/-- the value of a point expression -/
noncomputable def PT.ev (env : Nat → ℝ) (p : PT) : ℝ × ℝ := (p.1.ev env, p.2.ev env)

def subT (a b : PT) : PT := (.sub a.1 b.1, .sub a.2 b.2)
def crossT (a b : PT) : IE := .sub (.mul a.1 b.2) (.mul a.2 b.1)

lemma crossT_ev (env : Nat → ℝ) (a b c d : PT) :
    (crossT (subT a b) (subT c d)).ev env = cross (a.ev env - b.ev env) (c.ev env - d.ev env) := by
  simp [crossT, subT, IE.ev, PT.ev, cross]

/-- the apex depths, as Huet's conditions fix them -/
def aT : Fin 9 → IE := ![.v 5, .v 8, .c 1 1, .v 7, .v 6, .v 1, .c 0 1, .v 0, .v 2]

/-- the corners as point expressions (as `Yantra.corner`) -/
def cornT (i : Fin 9) : Fin 3 → PT :=
  ![(.sub (.c 0 1) (.v (9 + i.val)), .v i.val), (.v (9 + i.val), .v i.val), (.c 0 1, aT i)]

lemma cornT_ev (x : Fin 18 → ℝ) (i : Fin 9) (k : Fin 3) : (cornT i k).ev (env1 x) = (mk x).corner i k := by
  fin_cases i <;> fin_cases k <;> simp [cornT, aT, PT.ev, IE.ev, mk, Yantra.corner]

/-- the sides, indexed by `Fin 27`: side `n` is side `n % 3` of `t(n / 3 + 1)` -/
def sideOf (n : Fin 27) : Fin 9 × Fin 3 := (⟨n.val / 3, by omega⟩, ⟨n.val % 3, by omega⟩)

def endA (n : Fin 27) : PT := cornT (sideOf n).1 (![0, 1, 0] (sideOf n).2)
def endB (n : Fin 27) : PT := cornT (sideOf n).1 (![1, 2, 2] (sideOf n).2)

lemma side_eq (x : Fin 18 → ℝ) (n : Fin 27) :
    (mk x).side (sideOf n) = segment ℝ ((endA n).ev (env1 x)) ((endB n).ev (env1 x)) := by
  simp only [Yantra.side, endA, endB, cornT_ev]

lemma sideOf_surj (s : Fin 9 × Fin 3) : ∃ n, sideOf n = s :=
  ⟨⟨s.1.val * 3 + s.2.val, by omega⟩, by ext <;> simp [sideOf] <;> omega⟩

lemma sideOf_inj {n m : Fin 27} (h : sideOf n = sideOf m) : n = m := by
  simp only [sideOf, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega

/-! ## The sign certificate of one crossing -/

def DT (s t : Fin 27) : IE := crossT (subT (endB s) (endA s)) (subT (endB t) (endA t))
def LT (s t : Fin 27) : IE := crossT (subT (endA t) (endA s)) (subT (endB t) (endA t))
def MT (s t : Fin 27) : IE := crossT (subT (endA t) (endA s)) (subT (endB s) (endA s))
def NT (s t r : Fin 27) : IE :=
  .add (.mul (crossT (subT (endB r) (endA r)) (subT (endA s) (endA r))) (DT s t))
    (.mul (crossT (subT (endB r) (endA r)) (subT (endB s) (endA s))) (LT s t))
/-- the first coordinate of the crossing, times `D` -/
def P1T (s t : Fin 27) : IE := .add (.mul (endA s).1 (DT s t)) (.mul (LT s t) (.sub (endB s).1 (endA s).1))
def P2T (s t : Fin 27) : IE := .add (.mul (endA s).2 (DT s t)) (.mul (LT s t) (.sub (endB s).2 (endA s).2))
/-- `(z D - c D) D`, whose sign is the sign of `z - c` -/
def RT (zD c d : IE) : IE := .mul (.sub zD (.mul c d)) d

section
variable (lo hi : Nat → ℚ)
def Pos (e : IE) : Prop := 0 < (e.iv lo hi).1
def Neg (e : IE) : Prop := (e.iv lo hi).2 < 0
instance (e : IE) : Decidable (Pos lo hi e) := by unfold Pos; infer_instance
instance (e : IE) : Decidable (Neg lo hi e) := by unfold Neg; infer_instance

/-- the crossing of `s` and `t` is off side `r` -/
def NotOn (s t r : Fin 27) : Prop :=
  Pos lo hi (NT s t r) ∨ Neg lo hi (NT s t r) ∨
  (Neg lo hi (RT (P1T s t) (endA r).1 (DT s t)) ∧ Neg lo hi (RT (P1T s t) (endB r).1 (DT s t))) ∨
  (Pos lo hi (RT (P1T s t) (endA r).1 (DT s t)) ∧ Pos lo hi (RT (P1T s t) (endB r).1 (DT s t))) ∨
  (Neg lo hi (RT (P2T s t) (endA r).2 (DT s t)) ∧ Neg lo hi (RT (P2T s t) (endB r).2 (DT s t))) ∨
  (Pos lo hi (RT (P2T s t) (endA r).2 (DT s t)) ∧ Pos lo hi (RT (P2T s t) (endB r).2 (DT s t)))

instance (s t r : Fin 27) : Decidable (NotOn lo hi s t r) := by unfold NotOn; infer_instance

/-- the certificate that sides `s` and `t` cross at a sandhi -/
def PairOK (s t : Fin 27) : Prop :=
  (sideOf s).1 ≠ (sideOf t).1 ∧
  Pos lo hi (.mul (LT s t) (DT s t)) ∧ Pos lo hi (.mul (.sub (DT s t) (LT s t)) (DT s t)) ∧
  Pos lo hi (.mul (MT s t) (DT s t)) ∧ Pos lo hi (.mul (.sub (DT s t) (MT s t)) (DT s t)) ∧
  ∀ r : Fin 27, r ≠ s → r ≠ t → NotOn lo hi s t r

instance (s t : Fin 27) : Decidable (PairOK lo hi s t) := by unfold PairOK; infer_instance
end

/-- **one sandhi**: the crossing of `s` and `t` lies on exactly the sides `s` and `t`, and is not a corner -/
theorem sandhi_of (x : Fin 18 → ℝ) (lo hi : Nat → ℚ) (hb : ∀ i, (lo i : ℝ) ≤ env1 x i ∧ env1 x i ≤ hi i)
    (s t : Fin 27) (h : PairOK lo hi s t) :
    ∃ P : ℝ × ℝ, (∀ r, P ∈ (mk x).side (sideOf r) ↔ r = s ∨ r = t) ∧ ¬ (mk x).IsCorner P ∧
      (mk x).sidesThrough P = 2 := by
  obtain ⟨hst, hl0, hl1, hm0, hm1, hr⟩ := h
  have pos := fun e (he : Pos lo hi e) => IE.pos_of lo hi (env1 x) hb e he
  have neg := fun e (he : Neg lo hi e) => IE.neg_of lo hi (env1 x) hb e he
  set p1 := (endA s).ev (env1 x)
  set p2 := (endB s).ev (env1 x)
  set q1 := (endA t).ev (env1 x)
  set q2 := (endB t).ev (env1 x)
  have eD : (DT s t).ev (env1 x) = cross (p2 - p1) (q2 - q1) := crossT_ev _ _ _ _ _
  have eL : (LT s t).ev (env1 x) = cross (q1 - p1) (q2 - q1) := crossT_ev _ _ _ _ _
  have eM : (MT s t).ev (env1 x) = cross (q1 - p1) (p2 - p1) := crossT_ev _ _ _ _ _
  have l0 := pos _ hl0; have l1 := pos _ hl1; have m0 := pos _ hm0; have m1 := pos _ hm1
  simp only [IE.ev, eD, eL, eM] at l0 l1 m0 m1
  set D := cross (p2 - p1) (q2 - q1)
  have hD : D ≠ 0 := by intro h0; rw [h0] at l0; simp at l0
  have hD2 : 0 < D ^ 2 := by positivity
  set P := crossPt p1 p2 q1 q2
  have lam0 : 0 ≤ cross (q1 - p1) (q2 - q1) / D := by
    rw [div_nonneg_iff]; rcases lt_or_gt_of_ne hD with hn | hn
    · right; constructor <;> nlinarith
    · left; constructor <;> nlinarith
  have lam1 : cross (q1 - p1) (q2 - q1) / D ≤ 1 := by
    rw [div_le_one_iff]; rcases lt_or_gt_of_ne hD with hn | hn
    · right; right; constructor <;> nlinarith
    · left; constructor <;> nlinarith
  have mu0 : 0 ≤ cross (q1 - p1) (p2 - p1) / D := by
    rw [div_nonneg_iff]; rcases lt_or_gt_of_ne hD with hn | hn
    · right; constructor <;> nlinarith
    · left; constructor <;> nlinarith
  have mu1 : cross (q1 - p1) (p2 - p1) / D ≤ 1 := by
    rw [div_le_one_iff]; rcases lt_or_gt_of_ne hD with hn | hn
    · right; right; constructor <;> nlinarith
    · left; constructor <;> nlinarith
  have onS : P ∈ (mk x).side (sideOf s) := by rw [side_eq]; exact mem_seg_of _ _ _ lam0 lam1
  have onT : P ∈ (mk x).side (sideOf t) := by
    rw [side_eq, show P = _ from crossPt_other p1 p2 q1 q2 hD]; exact mem_seg_of _ _ _ mu0 mu1
  have offR : ∀ r, r ≠ s → r ≠ t → P ∉ (mk x).side (sideOf r) := by
    intro r hrs hrt
    rw [side_eq]
    set r1 := (endA r).ev (env1 x)
    set r2 := (endB r).ev (env1 x)
    have eN : (NT s t r).ev (env1 x) = cross (r2 - r1) (P - r1) * D := by
      rw [crossPt_cross p1 p2 q1 q2 r1 r2 hD]
      simp only [NT, IE.ev, crossT_ev, eD, eL]; rfl
    have eP1 : (P1T s t).ev (env1 x) = P.1 * D := by
      rw [crossPt_coord1 p1 p2 q1 q2 hD]; simp only [P1T, IE.ev, eD, eL]; rfl
    have eP2 : (P2T s t).ev (env1 x) = P.2 * D := by
      rw [crossPt_coord2 p1 p2 q1 q2 hD]; simp only [P2T, IE.ev, eD, eL]; rfl
    have eR : ∀ zD c, (RT zD c (DT s t)).ev (env1 x) = (zD.ev (env1 x) - c.ev (env1 x) * D) * D := by
      intro zD c; simp only [RT, IE.ev, eD]
    rcases hr r hrs hrt with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := pos _ h1; rw [eN] at this
      exact not_mem_seg_cross (fun h0 => by rw [h0, zero_mul] at this; exact lt_irrefl _ this)
    · have := neg _ h1; rw [eN] at this
      exact not_mem_seg_cross (fun h0 => by rw [h0, zero_mul] at this; exact lt_irrefl _ this)
    · have a1 := neg _ h1; have a2 := neg _ h2; rw [eR] at a1 a2
      exact not_mem_seg_lt1 (lt_of_mulD eP1 a1) (lt_of_mulD eP1 a2)
    · have a1 := pos _ h1; have a2 := pos _ h2; rw [eR] at a1 a2
      exact not_mem_seg_gt1 (gt_of_mulD eP1 a1) (gt_of_mulD eP1 a2)
    · have a1 := neg _ h1; have a2 := neg _ h2; rw [eR] at a1 a2
      exact not_mem_seg_lt2 (lt_of_mulD eP2 a1) (lt_of_mulD eP2 a2)
    · have a1 := pos _ h1; have a2 := pos _ h2; rw [eR] at a1 a2
      exact not_mem_seg_gt2 (gt_of_mulD eP2 a1) (gt_of_mulD eP2 a2)
  have hiff : ∀ r, P ∈ (mk x).side (sideOf r) ↔ r = s ∨ r = t := by
    intro r; constructor
    · intro hP; by_contra hc; push Not at hc; exact offR r hc.1 hc.2 hP
    · rintro (rfl | rfl)
      · exact onS
      · exact onT
  have hne : s ≠ t := by rintro rfl; exact hst rfl
  refine ⟨P, hiff, ?_, ?_⟩
  · rintro ⟨i, k, hk⟩
    -- a corner lies on two different sides of its own triangle
    have two : ∃ a b : Fin 3, a ≠ b ∧ P ∈ (mk x).side (i, a) ∧ P ∈ (mk x).side (i, b) := by
      rw [hk]
      fin_cases k
      · exact ⟨0, 2, by decide, left_mem_segment _ _ _, left_mem_segment _ _ _⟩
      · exact ⟨0, 1, by decide, right_mem_segment _ _ _, left_mem_segment _ _ _⟩
      · exact ⟨1, 2, by decide, right_mem_segment _ _ _, right_mem_segment _ _ _⟩
    obtain ⟨a, b, hab, ha, hb'⟩ := two
    obtain ⟨na, hna⟩ := sideOf_surj (i, a)
    obtain ⟨nb, hnb⟩ := sideOf_surj (i, b)
    rw [← hna] at ha; rw [← hnb] at hb'
    have ia : (sideOf na).1 = i := by rw [hna]
    have ib : (sideOf nb).1 = i := by rw [hnb]
    have nab : na ≠ nb := by
      intro e; apply hab; have := congrArg Prod.snd (hna.symm.trans (e ▸ hnb)); simpa using this
    rcases (hiff na).1 ha with rfl | rfl <;> rcases (hiff nb).1 hb' with rfl | rfl
    · exact nab rfl
    · exact hst (ia.trans ib.symm)
    · exact hst (ib.trans ia.symm)
    · exact nab rfl
  · unfold Yantra.sidesThrough
    have : {s' : Fin 9 × Fin 3 | P ∈ (mk x).side s'} = {sideOf s, sideOf t} := by
      ext s'
      obtain ⟨n, rfl⟩ := sideOf_surj s'
      change P ∈ (mk x).side (sideOf n) ↔ _
      rw [hiff n, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro (h | h)
        · exact Or.inl (sideOf_inj h)
        · exact Or.inr (sideOf_inj h)
    rw [this, Set.ncard_pair]
    intro e; exact hne (sideOf_inj e)

/-- **at least as many sandhis as certified crossings**: a list of distinct pairs `s < t`, each certified, gives distinct
sandhis; so the number of sandhis is at least the length of the list, or the set is infinite (`ncard = 0`) -/
theorem sandhis_ge (x : Fin 18 → ℝ) (lo hi : Nat → ℚ) (hb : ∀ i, (lo i : ℝ) ≤ env1 x i ∧ env1 x i ≤ hi i)
    (L : List (Fin 27 × Fin 27)) (hL : L.Nodup) (hlt : ∀ p ∈ L, p.1 < p.2) (hok : ∀ p ∈ L, PairOK lo hi p.1 p.2) :
    L.length ≤ (mk x).sandhis ∨ (mk x).sandhis = 0 := by
  classical
  choose! f hf using fun p (hp : p ∈ L) => sandhi_of x lo hi hb p.1 p.2 (hok p hp)
  set S := {p : ℝ × ℝ | ¬ (mk x).IsCorner p ∧ (mk x).sidesThrough p = 2}
  by_cases hfin : S.Finite
  · left
    have hinj : Set.InjOn f {p | p ∈ L} := by
      intro p hp q hq e
      have h1 := (hf p hp).1; have h2 := (hf q hq).1
      have a1 := (h2 p.1).1 (e ▸ (h1 p.1).2 (Or.inl rfl))
      have a2 := (h2 p.2).1 (e ▸ (h1 p.2).2 (Or.inr rfl))
      have b1 := (h1 q.1).1 (e.symm ▸ (h2 q.1).2 (Or.inl rfl))
      have lp := hlt p hp; have lq := hlt q hq
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
      · exact absurd (a1.trans a2.symm) (ne_of_lt lp)
      · exact Prod.ext a1 a2
      · rcases b1 with b1 | b1 <;> omega
      · exact absurd (a1.trans a2.symm) (ne_of_lt lp)
    have hsub : f '' {p | p ∈ L} ⊆ S := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨(hf p hp).2.1, (hf p hp).2.2⟩
    have hcard : (f '' {p | p ∈ L}).ncard = L.length := by
      rw [hinj.ncard_image]
      rw [show {p | p ∈ L} = (L.toFinset : Set (Fin 27 × Fin 27)) by ext; simp, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hL]
    unfold Yantra.sandhis
    rw [← hcard]; exact Set.ncard_le_ncard hsub hfin
  · right; unfold Yantra.sandhis; exact Set.Infinite.ncard hfin

end YantraCert.V4
