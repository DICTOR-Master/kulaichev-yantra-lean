module

public import YantraCert.V4.Exist
public import YantraCert.V4.Sandhi

@[expose] public section

set_option maxHeartbeats 4000000

/-!
# Version 4: the traditional form and the DICTO Yantra (library form)

* `kulaichev_sandhis_ne`: Kulaichev's yantra has 28 distinct sandhis certified (the list `LK`), so not 24; hence it does
  not have the traditional form (`kulaichev_not_traditional`), and no figure meets Huet's conditions, Kulaichev's (a)–(d),
  admissibility and the traditional form (`no_classical_traditional`, `equal_great_not_traditional`).
* `dicto_exists`: a figure meets Huet's conditions, Kulaichev's (b), (c), (d), DICTO's Cleo-Antonius condition and
  admissibility; `dicto_near`: it is the only such figure in the box `NearDicto`, and every figure there is admissible.
-/

namespace YantraCert.Y

/-- the base depths of the DICTO Yantra, to 40 decimals -/
def dictoB : Fin 9 → ℝ := ![0.0439777261042180994437658890784236468896, 0.2085565871794933429837057478996553446201, 0.3257114052811785164322379986646916934472, 0.3970408583220801209151116308306944088854, 0.4725080774109159342064929306439264722382, 0.576510321707840427511505969737023869726, 0.6842408243369539233363856533514766320382, 0.8099409973266499850177022434287674464549, 0.9682686074586943741422847787587545440601]

/-- the half-widths of the DICTO Yantra, to 40 decimals -/
def dictoW : Fin 9 → ℝ := ![0.2050455698397809164179380825608732073557, 0.2616035704806675086362490680852619481356, 0.4686400385700504698899621660803989888289, 0.1210161838681610040211483491669901764847, 0.0967706733591454515722334263886930103312, 0.1349002827152118827197191572784138815807, 0.4648175111241396496140120214096437431639, 0.2625421450385647485784927907445625615425, 0.1752840873231087099438501978656744533704]

/-- the figure lies in the exact box of half-width `10⁻³⁰` around the DICTO Yantra -/
def Yantra.NearDicto (y : Yantra) : Prop :=
  ∀ i, |y.b i - dictoB i| ≤ 1 / 10 ^ 30 ∧ |y.w i - dictoW i| ≤ 1 / 10 ^ 30

end YantraCert.Y

namespace YantraCert.V4
open YantraCert YantraCert.Y

/-- the 28 crossings of Kulaichev's yantra certified as sandhis (sides numbered as in `sideOf`) -/
def LK : List (Fin 27 × Fin 27) := [(0, 19), (0, 20), (3, 22), (3, 23), (4, 21), (4, 22), (5, 21), (5, 23), (6, 16), (6, 17), (7, 19), (7, 24), (8, 20), (8, 24), (9, 25), (9, 26), (10, 12), (10, 13), (10, 16), (10, 18), (11, 12), (11, 14), (11, 17), (11, 18), (13, 15), (13, 25), (14, 15), (14, 26)]

/-- the 24 crossings of the DICTO Yantra certified as sandhis -/
def LD : List (Fin 27 × Fin 27) := [(0, 19), (0, 20), (3, 22), (3, 23), (4, 21), (4, 22), (5, 21), (5, 23), (6, 16), (6, 17), (7, 19), (7, 24), (8, 20), (8, 24), (9, 25), (9, 26), (10, 16), (10, 18), (11, 17), (11, 18), (13, 15), (13, 25), (14, 15), (14, 26)]

theorem kulaichev_sandhis_ne (y : Yantra) (h : y.Huet ∧ y.Kulaichev ∧ y.Admissible) : y.sandhis ≠ 24 := by
  obtain ⟨x, hx, rfl⟩ := inboxK y h
  rcases sandhis_ge x (lo1 dataK.c dataK.r) (hi1 dataK.c dataK.r) (env1_bounds _ _ x hx) LK (by decide +kernel) (by decide +kernel)
    (by decide +kernel) with h1 | h1
  · have : LK.length = 28 := rfl
    omega
  · omega

theorem kulaichev_not_traditional (y : Yantra) (h : y.Huet ∧ y.Kulaichev ∧ y.Admissible) :
    ¬ y.Traditional ∧ y.sandhis ≠ 24 :=
  ⟨fun ht => kulaichev_sandhis_ne y h ht.2.2.2, kulaichev_sandhis_ne y h⟩

theorem no_classical_traditional : ¬ ∃ y : Yantra, y.Huet ∧ y.Kulaichev ∧ y.Admissible ∧ y.Traditional := by
  rintro ⟨y, h1, h2, h3, h4⟩
  exact (kulaichev_not_traditional y ⟨h1, h2, h3⟩).1 h4

theorem equal_great_not_traditional (y : Yantra) (h : y.Huet ∧ y.EqualGreat ∧ y.KulaichevBCD ∧ y.Admissible) :
    ¬ y.Traditional :=
  (kulaichev_not_traditional y ⟨h.1, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩).1

theorem dicto_exists : ∃ y : Yantra, y.Huet ∧ y.KulaichevBCD ∧ y.CleoAntonius ∧ y.Admissible := by
  obtain ⟨x, -, h⟩ := existsD
  exact ⟨mk x, h⟩

/-! ## The box around the DICTO Yantra -/

lemma cD_eq : ∀ i : Fin 9, (dataD.c ⟨i.val, by omega⟩ : ℝ) = dictoB i ∧
    (dataD.c ⟨9 + i.val, by omega⟩ : ℝ) = dictoW i := by
  intro i; fin_cases i <;> simp [dataD, dictoB, dictoW] <;> norm_num

/-- the 18 unknowns of a figure -/
noncomputable def xOf (y : Yantra) : Fin 18 → ℝ := fun j =>
  if h : j.val < 9 then y.b ⟨j.val, h⟩ else y.w ⟨j.val - 9, by omega⟩

lemma env1_xOf_b (y : Yantra) (i : Fin 9) : env1 (xOf y) i.val = y.b i := by
  simp [env1, xOf, i.isLt, show i.val < 18 by omega]
lemma env1_xOf_w (y : Yantra) (i : Fin 9) : env1 (xOf y) (9 + i.val) = y.w i := by
  have : 9 + i.val < 18 := by omega
  simp [env1, xOf, this]

lemma rbox_iff (x : Fin 18 → ℝ) : RBox dataD.c dataD.r x ↔ (mk x).NearDicto := by
  have hr : ∀ j, (dataD.r j : ℝ) = 1 / 10 ^ 30 := by intro j; simp [dataD]
  constructor
  · intro hx i
    have a := hx ⟨i.val, by omega⟩; have b := hx ⟨9 + i.val, by omega⟩
    dsimp only at a b
    rw [hr, (cD_eq i).1] at a; rw [hr, (cD_eq i).2] at b
    simp only [mk]
    have ea : env1 x i.val = x ⟨i.val, by omega⟩ := by simp [env1, show i.val < 18 by omega]
    have eb : env1 x (9 + i.val) = x ⟨9 + i.val, by omega⟩ := by simp [env1, show 9 + i.val < 18 by omega]
    rw [ea, eb]; exact ⟨a, b⟩
  · intro hx j
    dsimp only
    rw [hr]
    by_cases hj : j.val < 9
    · have := (hx ⟨j.val, hj⟩).1
      have e := (cD_eq ⟨j.val, hj⟩).1
      simp only [mk] at this
      have ea : env1 x j.val = x j := by simp [env1, show j.val < 18 by omega]
      rw [ea, ← e] at this; exact this
    · have := (hx ⟨j.val - 9, by omega⟩).2
      have e := (cD_eq ⟨j.val - 9, by omega⟩).2
      simp only [mk] at this
      have ea : env1 x (9 + (j.val - 9)) = x j := by
        simp [env1, show 9 + (j.val - 9) < 18 by omega]; congr 1; ext; simp; omega
      rw [ea] at this
      have ej : (⟨9 + (j.val - 9), by omega⟩ : Fin 18) = j := by ext; simp; omega
      rw [ej] at e; rw [← e] at this; exact this

lemma mk_xOf (y : Yantra) (h : y.Huet) : mk (xOf y) = y := by
  obtain ⟨a2, a6, -, -, a7, a5, a8, a0, a4, a3, a1, -⟩ := h
  have eb : ∀ i : Fin 9, env1 (xOf y) i.val = y.b i := env1_xOf_b y
  have e0 := eb 0; have e1 := eb 1; have e2 := eb 2; have e5 := eb 5; have e6 := eb 6; have e7 := eb 7
  have e8 := eb 8
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at e0 e1 e2 e5 e6 e7 e8
  cases y with
  | mk b w a =>
    simp only [mk, Yantra.mk.injEq]
    refine ⟨funext fun i => env1_xOf_b _ i, funext fun i => env1_xOf_w _ i, ?_⟩
    simp only at a2 a6 a7 a5 a8 a0 a4 a3 a1 e0 e1 e2 e5 e6 e7 e8
    funext i
    fin_cases i
    · simp [e5, a0]
    · simp [e8, a1]
    · simp [a2]
    · simp [e7, a3]
    · simp [e6, a4]
    · simp [e1, a5]
    · simp [a6]
    · simp [e0, a7]
    · simp [e2, a8]

/-- the equations from the conditions (the converse of `Fig` and `Exist`) -/
lemma fe_of (x : Fin 18 → ℝ) (hH : (mk x).Huet) (hB : (mk x).KulaichevBCD) :
    ∀ k : Fin 18, k.val < 17 → (FeK k).ev (env1 x) = 0 := by
  obtain ⟨-, -, c2, c6, -, -, -, -, -, -, -, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := hH
  obtain ⟨cb, cc, d1, d2, d3⟩ := hB
  simp only [mk, Yantra.leg, Yantra.base, lineThrough, Concurrent, OnCircle, Fin.isValue, Matrix.cons_val_zero,
     Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod,
     Nat.reduceMod] at c2 c6 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 cb cc d1 d2 d3
  norm_num at c2 c6 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 cb cc d1 d2 d3
  -- (d) squared
  have hA : 0 < 1 / 2 - env1 x 4 := by linarith
  have dsq : (1 / 2 - env1 x 4) ^ 2 * ((env1 x 5 - env1 x 0) ^ 2 + env1 x 9 ^ 2) =
      env1 x 9 ^ 2 * (env1 x 5 - 1 / 2) ^ 2 := by
    set q := (env1 x 5 - env1 x 0) ^ 2 + env1 x 9 ^ 2
    have hq : 0 ≤ q := by positivity
    have hs : Real.sqrt q ≠ 0 := by
      intro h0; rw [h0, div_zero] at d3; linarith
    have e : (1 / 2 - env1 x 4) * Real.sqrt q = env1 x 9 * (env1 x 5 - 1 / 2) := by
      rw [d3]; field_simp
    have := congrArg (· ^ 2) e; simp only [mul_pow, Real.sq_sqrt hq] at this; linarith
  intro k hk
  fin_cases k <;> simp only [FeK, FeLK, List.getD_cons_zero, List.getD_cons_succ, IE.ev, Fin.val_mk] <;> norm_num <;>
    (try simp at hk) <;>
    first
    | linear_combination c2 | linear_combination c6 | linear_combination m1 | linear_combination m2
    | linear_combination m3 | linear_combination m4 | linear_combination m5 | linear_combination m6
    | linear_combination m7 | linear_combination m8 | linear_combination m9 | linear_combination m10
    | linear_combination m11 | linear_combination m12 | linear_combination cb | linear_combination cc
    | linear_combination dsq

theorem dicto_near : ∃! y : Yantra, y.Huet ∧ y.KulaichevBCD ∧ y.CleoAntonius ∧ y.NearDicto := by
  obtain ⟨x, hx, hH, hB, hC, -⟩ := existsD
  refine ⟨mk x, ⟨hH, hB, hC, (rbox_iff x).1 hx⟩, ?_⟩
  -- every such figure has its unknowns in the box and solves the system
  have solves : ∀ y : Yantra, y.Huet ∧ y.KulaichevBCD ∧ y.CleoAntonius ∧ y.NearDicto →
      RBox dataD.c dataD.r (xOf y) ∧ ∀ k, (FeD k).ev (env1 (xOf y)) = 0 := by
    rintro y ⟨h1, h2, h3, h4⟩
    have hm := mk_xOf y h1
    rw [← hm] at h1 h2 h3 h4
    have hb := (rbox_iff (xOf y)).2 h4
    refine ⟨hb, ?_⟩
    intro k
    by_cases hk : k.val < 17
    · rw [FeD_eq k hk]; exact fe_of _ h1 h2 k hk
    · have k17 : k = ⟨17, by decide⟩ := by ext; simp; omega
      subst k17
      have p6 := tst dataD _ hb (.v 6) (by decide +kernel)
      have p2 := tst dataD _ hb (.sub (.c 1 1) (.v 2)) (by decide +kernel)
      simp only [IE.ev] at p6 p2; norm_num at p2
      unfold Yantra.CleoAntonius at h3
      rw [two_div_phi_cube] at h3
      simp only [mk] at h3; norm_num at h3
      simp only [FeD, FeLD, List.getD_cons_zero, List.getD_cons_succ, IE.ev, Fin.val_mk, env1_99]
      norm_num
      have h6 : env1 (xOf y) 6 ≠ 0 := p6.ne'
      have h2 : 1 - env1 (xOf y) 2 ≠ 0 := by linarith
      field_simp at h3
      linear_combination h3
  intro y hy
  obtain ⟨b1, e1⟩ := solves y hy
  obtain ⟨b2, e2⟩ := solves (mk x) ⟨hH, hB, hC, (rbox_iff x).1 hx⟩
  have := kraw_unique FeD SeD dataD slopeD checkD _ _ b1 b2 e1 e2
  rw [← mk_xOf y hy.1, ← mk_xOf (mk x) hH, this]

theorem dicto_near_admissible (y : Yantra) (h : y.Huet ∧ y.KulaichevBCD ∧ y.CleoAntonius ∧ y.NearDicto) :
    y.Admissible := by
  obtain ⟨z, hz, hu⟩ := dicto_near
  obtain ⟨x, hx, hH, hB, hC, hA⟩ := existsD
  have e1 := hu y h
  have e2 := hu (mk x) ⟨hH, hB, hC, (rbox_iff x).1 hx⟩
  rw [e1, ← e2]; exact hA

end YantraCert.V4
