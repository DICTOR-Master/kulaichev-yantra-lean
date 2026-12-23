module

public import Mathlib

@[expose] public section

/-!
# Polynomial expressions with rational interval evaluation

`IE` is a small expression language (variables, rational constants, `+`, `-`, `*`). `IE.ev` evaluates an expression at a
real point; `IE.iv` evaluates it on a box with rational ends, by exact rational interval arithmetic (no rounding).
`IE.iv_sound`: if every variable lies in its interval, the value lies in the computed interval. The interval of an
expression is a computation on rationals, so a sign test on a box is checked by `decide +kernel`.
-/

namespace YantraCert.V4

/-- polynomial expressions: variables, rational constants `n / d`, sum, difference, product -/
inductive IE where
  | v (i : Nat)
  | c (n : Int) (d : Nat)
  | add (a b : IE)
  | sub (a b : IE)
  | mul (a b : IE)
  deriving Inhabited

namespace IE

/-- the value at a real point -/
noncomputable def ev (x : Nat → ℝ) : IE → ℝ
  | v i => x i
  | c n d => (n : ℝ) / (d : ℝ)
  | add a b => ev x a + ev x b
  | sub a b => ev x a - ev x b
  | mul a b => ev x a * ev x b

/-- the product of two intervals -/
def imul (p q : ℚ × ℚ) : ℚ × ℚ :=
  let a := p.1 * q.1
  let b := p.1 * q.2
  let e := p.2 * q.1
  let f := p.2 * q.2
  (min (min a b) (min e f), max (max a b) (max e f))

/-- the interval of an expression on the box `[lo i, hi i]` -/
def iv (lo hi : Nat → ℚ) : IE → ℚ × ℚ
  | v i => (lo i, hi i)
  | c n d => ((n : ℚ) / d, (n : ℚ) / d)
  | add a b => ((iv lo hi a).1 + (iv lo hi b).1, (iv lo hi a).2 + (iv lo hi b).2)
  | sub a b => ((iv lo hi a).1 - (iv lo hi b).2, (iv lo hi a).2 - (iv lo hi b).1)
  | mul a b => imul (iv lo hi a) (iv lo hi b)

lemma imul_sound (p q : ℚ × ℚ) (x y : ℝ) (hx : (p.1 : ℝ) ≤ x ∧ x ≤ p.2) (hy : (q.1 : ℝ) ≤ y ∧ y ≤ q.2) :
    ((imul p q).1 : ℝ) ≤ x * y ∧ x * y ≤ (imul p q).2 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [imul]
  push_cast
  have h1 : min (min ((p.1 : ℝ) * q.1) (p.1 * q.2)) (min (p.2 * q.1) (p.2 * q.2)) ≤ x * y := by
    rcases le_total 0 y with hy0 | hy0
    · -- y ≥ 0: x y ≥ p.1 y, and p.1 y lies between p.1 q.1 and p.1 q.2
      have e1 : (p.1 : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      rcases le_total 0 (p.1 : ℝ) with hp | hp
      · have : (p.1 : ℝ) * q.1 ≤ p.1 * y := mul_le_mul_of_nonneg_left hy1 hp
        exact le_trans (min_le_left _ _ |>.trans (min_le_left _ _)) (this.trans e1)
      · have : (p.1 : ℝ) * q.2 ≤ p.1 * y := mul_le_mul_of_nonpos_left hy2 hp
        exact le_trans (min_le_left _ _ |>.trans (min_le_right _ _)) (this.trans e1)
    · have e1 : (p.2 : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy0
      rcases le_total 0 (p.2 : ℝ) with hp | hp
      · have : (p.2 : ℝ) * q.1 ≤ p.2 * y := mul_le_mul_of_nonneg_left hy1 hp
        exact le_trans (min_le_right _ _ |>.trans (min_le_left _ _)) (this.trans e1)
      · have : (p.2 : ℝ) * q.2 ≤ p.2 * y := mul_le_mul_of_nonpos_left hy2 hp
        exact le_trans (min_le_right _ _ |>.trans (min_le_right _ _)) (this.trans e1)
  have h2 : x * y ≤ max (max ((p.1 : ℝ) * q.1) (p.1 * q.2)) (max (p.2 * q.1) (p.2 * q.2)) := by
    rcases le_total 0 y with hy0 | hy0
    · have e1 : x * y ≤ (p.2 : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy0
      rcases le_total 0 (p.2 : ℝ) with hp | hp
      · have : (p.2 : ℝ) * y ≤ p.2 * q.2 := mul_le_mul_of_nonneg_left hy2 hp
        exact le_trans (e1.trans this) (le_max_right _ _ |>.trans (le_max_right _ _))
      · have : (p.2 : ℝ) * y ≤ p.2 * q.1 := mul_le_mul_of_nonpos_left hy1 hp
        exact le_trans (e1.trans this) (le_max_left _ _ |>.trans (le_max_right _ _))
    · have e1 : x * y ≤ (p.1 : ℝ) * y := mul_le_mul_of_nonpos_right hx1 hy0
      rcases le_total 0 (p.1 : ℝ) with hp | hp
      · have : (p.1 : ℝ) * y ≤ p.1 * q.2 := mul_le_mul_of_nonneg_left hy2 hp
        exact le_trans (e1.trans this) (le_max_right _ _ |>.trans (le_max_left _ _))
      · have : (p.1 : ℝ) * y ≤ p.1 * q.1 := mul_le_mul_of_nonpos_left hy1 hp
        exact le_trans (e1.trans this) (le_max_left _ _ |>.trans (le_max_left _ _))
  exact ⟨h1, h2⟩

/-- **soundness of the interval evaluation** -/
theorem iv_sound (lo hi : Nat → ℚ) (x : Nat → ℝ) (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) :
    ∀ e : IE, ((iv lo hi e).1 : ℝ) ≤ ev x e ∧ ev x e ≤ (iv lo hi e).2
  | v i => by simpa [iv, ev] using hx i
  | c n d => by simp [iv, ev]
  | add a b => by
      have ha := iv_sound lo hi x hx a
      have hb := iv_sound lo hi x hx b
      simp only [iv, ev]; push_cast
      exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩
  | sub a b => by
      have ha := iv_sound lo hi x hx a
      have hb := iv_sound lo hi x hx b
      simp only [iv, ev]; push_cast
      exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩
  | mul a b => by
      have ha := iv_sound lo hi x hx a
      have hb := iv_sound lo hi x hx b
      simp only [iv, ev]
      exact imul_sound _ _ _ _ ha hb

/-- a positive lower end proves the value positive -/
theorem pos_of (lo hi : Nat → ℚ) (x : Nat → ℝ) (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) (e : IE)
    (h : 0 < (iv lo hi e).1) : 0 < ev x e := by
  have := (iv_sound lo hi x hx e).1
  have h' : (0 : ℝ) < (iv lo hi e).1 := by exact_mod_cast h
  linarith

/-- a negative upper end proves the value negative -/
theorem neg_of (lo hi : Nat → ℚ) (x : Nat → ℝ) (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) (e : IE)
    (h : (iv lo hi e).2 < 0) : ev x e < 0 := by
  have := (iv_sound lo hi x hx e).2
  have h' : ((iv lo hi e).2 : ℝ) < 0 := by exact_mod_cast h
  linarith

/-- the sign of an interval: `1` positive, `2` negative, `0` undecided -/
def sgn (p : ℚ × ℚ) : Nat := if 0 < p.1 then 1 else if p.2 < 0 then 2 else 0

theorem sgn_sound (lo hi : Nat → ℚ) (x : Nat → ℝ) (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) (e : IE) :
    (sgn (iv lo hi e) = 1 → 0 < ev x e) ∧ (sgn (iv lo hi e) = 2 → ev x e < 0) := by
  unfold sgn
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h1 : 0 < (iv lo hi e).1
    · exact pos_of lo hi x hx e h1
    · by_cases h2 : (iv lo hi e).2 < 0 <;> simp [h1, h2] at h
  · by_cases h1 : 0 < (iv lo hi e).1
    · simp [h1] at h
    · by_cases h2 : (iv lo hi e).2 < 0
      · exact neg_of lo hi x hx e h2
      · simp [h1, h2] at h

end IE

end YantraCert.V4
