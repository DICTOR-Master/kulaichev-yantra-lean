module

public import YantraCert.Unique4
public import YantraCert.Other.KBox
public import YantraCert.Other.KExAll
public import YantraCert.BoxQ
public import YantraCert.Frac2

@[expose] public section

/-!
# Existence of the second real solution: the point, the named quantities, the signs on the small box

As `ExistBase`, for the small box `Xs` of `KBox2`: `xs` is the zero of `F~` there (`KBox2.exists_S`, Banach's fixed-point
theorem), `u = xs 0`, `τ = xs 1`, `ρ = xs 2`, `t = u τ`, `S = (1 + ρ (1 - u) u²) / (1 + u²)`, and the named quantities are
the stored fractions `W i = N_i(u, t, S) / D_i(u, t, S)`.
-/

namespace YantraCert.Y2
open YantraCert YantraCert.Deriv

noncomputable def xs : Fin 3 → ℝ := Classical.choose KBox2.exists_S
lemma xs_spec : InBox KBox2.cS KBox2.rS xs ∧ ∀ k, KBox.F k xs = 0 := Classical.choose_spec KBox2.exists_S

lemma xs_bounds : ∀ j, (KBox2.LS j : ℝ) / KBox2.QS ≤ xs j ∧ xs j ≤ (KBox2.HS j : ℝ) / KBox2.QS := KBox.inb xs_spec.1

noncomputable def eu : ℝ := xs 0
noncomputable def etau : ℝ := xs 1
noncomputable def er : ℝ := xs 2
noncomputable def et : ℝ := eu * etau
noncomputable def eS : ℝ := (1 + er * (1 - eu) * eu ^ 2) / (1 + eu ^ 2)

lemma eu_pos : 0 < xs 0 := by have := (xs_bounds 0).1; simp [KBox2.LS, KBox2.QS] at this; linarith
lemma eu_lt1 : xs 0 < 1 := by have := (xs_bounds 0).2; simp [KBox2.HS, KBox2.QS] at this; linarith

/-- the substitution at the point -/
lemma subst_x (P : ZP) (d : Nat) (hd : P.zdeg d = true) :
    (ZP.substH PX PY PZn PZd d P).eval (xs 0) (xs 1) (xs 2) = P.eval eu et eS * (1 + eu ^ 2) ^ d := by
  have hd0 : PZd.eval (xs 0) (xs 1) (xs 2) ≠ 0 := by simp [PZd, ZP.eval]; positivity
  rw [ZP.eval_substH PX PY PZn PZd P d hd _ _ _ hd0]
  have ex : PX.eval (xs 0) (xs 1) (xs 2) = eu := by simp [PX, ZP.eval, eu]
  have ey : PY.eval (xs 0) (xs 1) (xs 2) = et := by simp [PY, ZP.eval, et, eu, etau]
  have ez : PZn.eval (xs 0) (xs 1) (xs 2) / PZd.eval (xs 0) (xs 1) (xs 2) = eS := by
    simp [PZn, PZd, ZP.eval, eS, eu, er]; ring
  have ezd : PZd.eval (xs 0) (xs 1) (xs 2) = 1 + eu ^ 2 := by simp [PZd, ZP.eval, eu]
  rw [ex, ey, ez, ezd]

/-- the link between the core sign check and its proved twin -/
lemma boxSignN_eq (p : SP) :
    p.boxSignN KEx2.QS2 931970882197930148370200682263002636091472 262643955230060507586304061181935470111451
      3875877854892039203166388456020499475143969 931970882197930148370200682265201659347024
      262643955230060507586304061184134493367003 3875877854892039203166388456022698498399521 =
      p.boxSign KBox2.QS KBox2.LS KBox2.HS := rfl

lemma box_sign1 (p : SP) (hd : p.degOK = true)
    (h : p.boxSignN KEx2.QS2 931970882197930148370200682263002636091472 262643955230060507586304061181935470111451
      3875877854892039203166388456020499475143969 931970882197930148370200682265201659347024
      262643955230060507586304061184134493367003 3875877854892039203166388456022698498399521 = 1) :
    0 < p.eval (xs 0) (xs 1) (xs 2) := by
  rw [boxSignN_eq] at h
  exact (p.boxSign_sound hd KBox2.QS (by decide) KBox2.LS KBox2.HS xs xs_bounds).1 h

lemma box_sign2 (p : SP) (hd : p.degOK = true)
    (h : p.boxSignN KEx2.QS2 931970882197930148370200682263002636091472 262643955230060507586304061181935470111451
      3875877854892039203166388456020499475143969 931970882197930148370200682265201659347024
      262643955230060507586304061184134493367003 3875877854892039203166388456022698498399521 = 2) :
    p.eval (xs 0) (xs 1) (xs 2) < 0 := by
  rw [boxSignN_eq] at h
  exact (p.boxSign_sound hd KBox2.QS (by decide) KBox2.LS KBox2.HS xs xs_bounds).2 h

/-- the named quantities of the rebuilt figure -/
noncomputable def W (i : Nat) : ℝ := (nth (ZP.nil, ZP.one) T i).1.eval eu et eS / (nth (ZP.nil, ZP.one) T i).2.eval eu et eS

lemma inv_W (i : Nat) (h : (nth (ZP.nil, ZP.one) T i).2.eval eu et eS ≠ 0) : Inv T W eu et eS i :=
  ⟨div_mul_cancel₀ _ h, h⟩
lemma inv_W0 : Inv T W eu et eS 0 := inv_W 0 (by show D0.eval _ _ _ ≠ 0; simp [D0, ZP.eval])
lemma inv_W1 : Inv T W eu et eS 1 := inv_W 1 (by show D1.eval _ _ _ ≠ 0; simp [D1, ZP.eval])
lemma inv_W2 : Inv T W eu et eS 2 := inv_W 2 (by show D2.eval _ _ _ ≠ 0; simp [D2, ZP.eval])
lemma W0 : W 0 = eu := by show N0.eval _ _ _ / D0.eval _ _ _ = eu; simp [N0, D0, ZP.eval]
lemma W1 : W 1 = et := by show N1.eval _ _ _ / D1.eval _ _ _ = et; simp [N1, D1, ZP.eval]
lemma W2 : W 2 = eS := by show N2.eval _ _ _ / D2.eval _ _ _ = eS; simp [N2, D2, ZP.eval]

end YantraCert.Y2
