module

public import YantraCert.V4.IE
public import YantraCert.Krawczyk

@[expose] public section

/-!
# Krawczyk's test for a system of 18 polynomial equations, checked on rationals

The unknowns are 18 reals. Each equation `Fe k` and each slope `Se k j` is an `IE` expression: in `Fe k` the variables
`0..17` are the unknowns; in `Se k j` the variables `0..17` are a point `x` and `18..35` a point `m`. Variable `99` is `√5`
in both (enclosed in `[s5lo, s5hi]`). `kraw_exists` turns one rational check (`KCheck`, decided by the kernel) and the slope
identity into a zero of the system in the box `c ± r`, by `krawczyk_exists` (Banach's fixed-point theorem).
-/

namespace YantraCert.V4
open YantraCert Finset

/-- a lower and an upper rational bound of `√5` -/
def s5lo : ℚ := 2236067977499789696409173668731276235440618359611525724270897 / 1000000000000000000000000000000000000000000000000000000000000
def s5hi : ℚ := 2236067977499789696409173668731276235440618359611525724270898 / 1000000000000000000000000000000000000000000000000000000000000

lemma s5_bounds : (s5lo : ℝ) ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ s5hi := by
  constructor
  · rw [Real.le_sqrt (by norm_num [s5lo]) (by norm_num)]; norm_num [s5lo]
  · rw [Real.sqrt_le_left (by norm_num [s5hi])]; norm_num [s5hi]

/-- the values of the variables at one point -/
noncomputable def env1 (x : Fin 18 → ℝ) : Nat → ℝ := fun i =>
  if h : i < 18 then x ⟨i, h⟩ else if i = 99 then Real.sqrt 5 else 0

/-- the values of the variables at a pair of points -/
noncomputable def env2 (x m : Fin 18 → ℝ) : Nat → ℝ := fun i =>
  if h : i < 18 then x ⟨i, h⟩ else if h2 : i < 36 then m ⟨i - 18, by omega⟩ else if i = 99 then Real.sqrt 5 else 0

/-- lower and upper ends of the box `c ± r` for one point -/
def lo1 (c r : Fin 18 → ℚ) : Nat → ℚ := fun i => if h : i < 18 then c ⟨i, h⟩ - r ⟨i, h⟩ else if i = 99 then s5lo else 0
def hi1 (c r : Fin 18 → ℚ) : Nat → ℚ := fun i => if h : i < 18 then c ⟨i, h⟩ + r ⟨i, h⟩ else if i = 99 then s5hi else 0

/-- lower and upper ends of the box for a pair of points -/
def lo2 (c r : Fin 18 → ℚ) : Nat → ℚ := fun i =>
  if h : i < 18 then c ⟨i, h⟩ - r ⟨i, h⟩ else if h2 : i < 36 then c ⟨i - 18, by omega⟩ - r ⟨i - 18, by omega⟩
  else if i = 99 then s5lo else 0
def hi2 (c r : Fin 18 → ℚ) : Nat → ℚ := fun i =>
  if h : i < 18 then c ⟨i, h⟩ + r ⟨i, h⟩ else if h2 : i < 36 then c ⟨i - 18, by omega⟩ + r ⟨i - 18, by omega⟩
  else if i = 99 then s5hi else 0

/-- the box with rational centre and radius, as reals -/
def RBox (c r : Fin 18 → ℚ) (x : Fin 18 → ℝ) : Prop := InBox (fun j => (c j : ℝ)) (fun j => (r j : ℝ)) x

lemma bnd_of_abs {x c r : ℝ} (h : |x - c| ≤ r) : c - r ≤ x ∧ x ≤ c + r := by
  constructor <;> linarith [abs_le.mp h]

lemma env1_bounds (c r : Fin 18 → ℚ) (x : Fin 18 → ℝ) (hx : RBox c r x) :
    ∀ i, (lo1 c r i : ℝ) ≤ env1 x i ∧ env1 x i ≤ hi1 c r i := by
  intro i
  unfold lo1 hi1 env1
  by_cases h : i < 18
  · simp only [h, dite_true]; push_cast; exact bnd_of_abs (hx ⟨i, h⟩)
  · simp only [h, dite_false]
    by_cases h9 : i = 99
    · simp only [h9, ite_true]; exact s5_bounds
    · simp [h9]

lemma env2_bounds (c r : Fin 18 → ℚ) (x m : Fin 18 → ℝ) (hx : RBox c r x) (hm : RBox c r m) :
    ∀ i, (lo2 c r i : ℝ) ≤ env2 x m i ∧ env2 x m i ≤ hi2 c r i := by
  intro i
  unfold lo2 hi2 env2
  by_cases h : i < 18
  · simp only [h, dite_true]; push_cast; exact bnd_of_abs (hx ⟨i, h⟩)
  · simp only [h, dite_false]
    by_cases h2 : i < 36
    · simp only [h2, dite_true]; push_cast; exact bnd_of_abs (hm ⟨i - 18, by omega⟩)
    · simp only [h2, dite_false]
      by_cases h9 : i = 99
      · simp only [h9, ite_true]; exact s5_bounds
      · simp [h9]

/-- the data of one Krawczyk certificate: centre, radius, slope enclosures, the matrix `Y`, its inverse `Z`, the bound
matrix `M`, and a bound `Fb` of `|F (c)|` -/
structure KData where
  c : Fin 18 → ℚ
  r : Fin 18 → ℚ
  l : Fin 18 → Fin 18 → ℚ
  h : Fin 18 → Fin 18 → ℚ
  Y : Fin 18 → Fin 18 → ℚ
  Z : Fin 18 → Fin 18 → ℚ
  M : Fin 18 → Fin 18 → ℚ
  Fb : Fin 18 → ℚ

/-- every condition of Krawczyk's test, on rationals -/
def KCheck (Fe : Fin 18 → IE) (Se : Fin 18 → Fin 18 → IE) (D : KData) : Prop :=
  (∀ k j, D.l k j ≤ ((Se k j).iv (lo2 D.c D.r) (hi2 D.c D.r)).1 ∧ ((Se k j).iv (lo2 D.c D.r) (hi2 D.c D.r)).2 ≤ D.h k j) ∧
  (∀ k j, D.l k j ≤ D.h k j) ∧
  (∀ i j, |(if i = j then (1 : ℚ) else 0) - ∑ k, D.Y i k * ((D.l k j + D.h k j) / 2)| +
      ∑ k, |D.Y i k| * ((D.h k j - D.l k j) / 2) ≤ D.M i j) ∧
  (∀ i, 0 < D.r i) ∧
  (∀ i, ∑ j, D.M i j * D.r j ≤ (1 / 2) * D.r i) ∧
  (∀ k, -D.Fb k ≤ ((Fe k).iv (lo1 D.c 0) (hi1 D.c 0)).1 ∧ ((Fe k).iv (lo1 D.c 0) (hi1 D.c 0)).2 ≤ D.Fb k) ∧
  (∀ i, ∑ k, |D.Y i k| * D.Fb k + ∑ j, D.M i j * D.r j ≤ D.r i) ∧
  (∀ i l, ∑ k, D.Z i k * D.Y k l = if i = l then 1 else 0)

instance (Fe : Fin 18 → IE) (Se : Fin 18 → Fin 18 → IE) (D : KData) : Decidable (KCheck Fe Se D) := by
  unfold KCheck; infer_instance

/-- **a zero in the box**: the slope identity and the rational check give a zero of the system -/
theorem kraw_exists (Fe : Fin 18 → IE) (Se : Fin 18 → Fin 18 → IE) (D : KData)
    (hS : ∀ x m : Fin 18 → ℝ, ∀ k, (Fe k).ev (env1 x) - (Fe k).ev (env1 m) =
      ∑ j, (Se k j).ev (env2 x m) * (x j - m j))
    (hC : KCheck Fe Se D) :
    ∃ x, RBox D.c D.r x ∧ ∀ k, (Fe k).ev (env1 x) = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hC
  have hFc : ∀ k, |(Fe k).ev (env1 (fun j => (D.c j : ℝ)))| ≤ D.Fb k := by
    intro k
    have hb : ∀ i, (lo1 D.c 0 i : ℝ) ≤ env1 (fun j => (D.c j : ℝ)) i ∧ env1 (fun j => (D.c j : ℝ)) i ≤ hi1 D.c 0 i := by
      apply env1_bounds
      intro j; simp
    have := IE.iv_sound _ _ _ hb (Fe k)
    have e1 : (-(D.Fb k : ℝ)) ≤ ((Fe k).iv (lo1 D.c 0) (hi1 D.c 0)).1 := by exact_mod_cast (c5 k).1
    have e2 : (((Fe k).iv (lo1 D.c 0) (hi1 D.c 0)).2 : ℝ) ≤ D.Fb k := by exact_mod_cast (c5 k).2
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  refine krawczyk_exists (fun k x => (Fe k).ev (env1 x)) (fun k j x m => (Se k j).ev (env2 x m))
    (fun j => (D.c j : ℝ)) (fun j => (D.r j : ℝ)) (fun k j => (D.l k j : ℝ)) (fun k j => (D.h k j : ℝ))
    (fun i k => (D.Y i k : ℝ)) (fun i k => (D.Z i k : ℝ)) (fun i j => (D.M i j : ℝ)) (1 / 2)
    (fun x m _ _ k => hS x m k) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro x m hx hm k j
    have hb := env2_bounds D.c D.r x m hx hm
    have := IE.iv_sound _ _ _ hb (Se k j)
    have e1 : (D.l k j : ℝ) ≤ ((Se k j).iv (lo2 D.c D.r) (hi2 D.c D.r)).1 := by exact_mod_cast (c0 k j).1
    have e2 : (((Se k j).iv (lo2 D.c D.r) (hi2 D.c D.r)).2 : ℝ) ≤ D.h k j := by exact_mod_cast (c0 k j).2
    exact ⟨e1.trans this.1, this.2.trans e2⟩
  · intro k j; exact_mod_cast c1 k j
  · intro i j
    have := c2 i j
    have h' : ((|(if i = j then (1 : ℚ) else 0) - ∑ k, D.Y i k * ((D.l k j + D.h k j) / 2)| +
      ∑ k, |D.Y i k| * ((D.h k j - D.l k j) / 2) : ℚ) : ℝ) ≤ (D.M i j : ℝ) := by exact_mod_cast this
    push_cast at h'
    convert h' using 3
    split_ifs <;> simp
  · intro i; exact_mod_cast c3 i
  · intro i
    have h' : ((∑ j, D.M i j * D.r j : ℚ) : ℝ) ≤ (((1 / 2) * D.r i : ℚ) : ℝ) := by exact_mod_cast c4 i
    push_cast at h'; exact h'
  · intro i
    have h' : ((∑ k, |D.Y i k| * D.Fb k + ∑ j, D.M i j * D.r j : ℚ) : ℝ) ≤ (D.r i : ℝ) := by exact_mod_cast c6 i
    push_cast at h'
    have hs : |∑ k, (D.Y i k : ℝ) * (Fe k).ev (env1 (fun j => (D.c j : ℝ)))| ≤ ∑ k, |(D.Y i k : ℝ)| * D.Fb k := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hFc k) (abs_nonneg _)
    linarith
  · intro i l
    have h' : ((∑ k, D.Z i k * D.Y k l : ℚ) : ℝ) = ((if i = l then (1 : ℚ) else 0 : ℚ) : ℝ) := by
      exact_mod_cast c7 i l
    push_cast at h'
    rw [h']; split_ifs <;> simp

/-- **at most one zero in the box** -/
theorem kraw_unique (Fe : Fin 18 → IE) (Se : Fin 18 → Fin 18 → IE) (D : KData)
    (hS : ∀ x m : Fin 18 → ℝ, ∀ k, (Fe k).ev (env1 x) - (Fe k).ev (env1 m) =
      ∑ j, (Se k j).ev (env2 x m) * (x j - m j))
    (hC : KCheck Fe Se D) (x x' : Fin 18 → ℝ) (hx : RBox D.c D.r x) (hx' : RBox D.c D.r x')
    (h0 : ∀ k, (Fe k).ev (env1 x) = 0) (h0' : ∀ k, (Fe k).ev (env1 x') = 0) : x = x' := by
  obtain ⟨c0, c1, c2, c3, c4, -, -, -⟩ := hC
  refine krawczyk_unique (fun k x => (Fe k).ev (env1 x)) (fun k j x m => (Se k j).ev (env2 x m))
    (fun j => (D.c j : ℝ)) (fun j => (D.r j : ℝ)) (fun k j => (D.l k j : ℝ)) (fun k j => (D.h k j : ℝ))
    (fun i k => (D.Y i k : ℝ)) (fun i j => (D.M i j : ℝ))
    (fun x m _ _ k => hS x m k) ?_ ?_ ?_ ?_ ?_ x x' hx hx' h0 h0'
  · intro x m hx hm k j
    have hb := env2_bounds D.c D.r x m hx hm
    have := IE.iv_sound _ _ _ hb (Se k j)
    have e1 : (D.l k j : ℝ) ≤ ((Se k j).iv (lo2 D.c D.r) (hi2 D.c D.r)).1 := by exact_mod_cast (c0 k j).1
    have e2 : (((Se k j).iv (lo2 D.c D.r) (hi2 D.c D.r)).2 : ℝ) ≤ D.h k j := by exact_mod_cast (c0 k j).2
    exact ⟨e1.trans this.1, this.2.trans e2⟩
  · intro k j; exact_mod_cast c1 k j
  · intro i j
    have h' : ((|(if i = j then (1 : ℚ) else 0) - ∑ k, D.Y i k * ((D.l k j + D.h k j) / 2)| +
      ∑ k, |D.Y i k| * ((D.h k j - D.l k j) / 2) : ℚ) : ℝ) ≤ (D.M i j : ℝ) := by exact_mod_cast c2 i j
    push_cast at h'
    convert h' using 3
    split_ifs <;> simp
  · intro i; exact_mod_cast c3 i
  · intro i
    have h' : ((∑ j, D.M i j * D.r j : ℚ) : ℝ) ≤ (((1 / 2) * D.r i : ℚ) : ℝ) := by exact_mod_cast c4 i
    have hr : (0 : ℝ) < D.r i := by exact_mod_cast c3 i
    push_cast at h'; linarith

lemma env1_99 (x : Fin 18 → ℝ) : env1 x 99 = Real.sqrt 5 := by simp [env1]

end YantraCert.V4
