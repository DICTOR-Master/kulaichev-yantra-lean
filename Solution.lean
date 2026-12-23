module

public import Mathlib
public import YantraCert.Main
public import YantraCert.Other.Main
public import YantraCert.V4.Main

@[expose] public section

/-!
# Proved solution: Kulaichev's Śrī Yantra is unique

**Informal statement.** Take a circle of diameter 1 and nine isosceles triangles `t1, …, t9` with a common vertical axis,
`t1–t5` pointing down and `t6–t9` pointing up. Suppose they meet Huet's conditions, in the form given by Chiodo:

* the two great triangles `t3` and `t7` are inscribed;
* seven apexes lie on bases;
* the 18 marmas (nine mirror pairs of triple points: a leg, a base and a leg pass through one point) and the 6 corner
  touches (three mirror pairs) hold.

Add Kulaichev's four conditions:

* (a) the two great triangles are congruent;
* (b) the corners of `t1` lie on the circle;
* (c) the corners of `t9` lie on the circle;
* (d) the centre of the circle is the incentre of the innermost triangle, the one bounded by the legs of `t1` and the base
  of `t5`.

Finally, ask for admissibility as in DICTO's #103, Theorem 1: the bases are strictly ordered, every half-width is positive,
every apex lies on the correct side of its base, and every corner lies in the closed disc. Then exactly one such figure
exists. This settles, for admissible figures, the uniqueness question A. P. Kulaichev asked in 1984 (he asked it without
the admissibility of #103) (*IJHS* 19.3, p. 285: system 2 "may or may not possess other real
roots"; p. 284: "at least, one real solution" is presumed). Chiodo (*C. R. Math.* 359, 2021) called it still open
("toujours ouverte", p. 381; in English, p. 387: Kulaichev "argues that the answer is out of reach").

**The other real solution.** #103 (Theorem 14) finds one other real solution of the same equations, with (d) squared, at
`w7/b7 = 0.66866…`; it is not admissible (its bases are out of order and two half-widths are negative), so it is not a
yantra. `kulaichev_other` proves that it exists and is unique in an exact rational box, `kulaichev_other_not_admissible`
proves the failures that #103 lists, and `kulaichev_two_solutions` gives both solutions. Not formalised: that the equations
have no further real solution in the whole range of admissibility (the count in #103). The marmas and corner touches are
stated on the full lines through the legs and bases, not on the segments.

**Frame.** The axis is the line `x = 0`, and the depth `d` is measured downwards from the top point of the circle, so the
circle is `x² + d² - d = 0`. Triangle `t(i+1)` has base depth `b i`, base half-width `w i` and apex `(0, a i)`, for
`i : Fin 9`. By the mirror symmetry, each condition is stated on the right half. The labels, the orientation and the scale are
fixed by this frame, so "exactly one" means exactly one 27-tuple `(b, w, a)`.

**Sources.** G. Huet (*Theor. Comput. Sci.* 281, 2002) gave the conditions: a problem "with 4 degrees of freedom, which
admits several solutions" (author's version, pp. 2–3). A. Chiodo (2021, pp. 381, 387) gave the form used here.
A. P. Kulaichev (1984, pp. 284–285) added (a)–(d). C. S. Rao (*IJHS* 33.3, 1998) computed the same figure numerically,
as his constraints 1, 2, 8, 9, 20 (p. 224, Table 3), with no claim of uniqueness. V.-V. Pustynski (*IJHS* 49.3,
2014) concluded uniqueness from plots of each step on grids of 10,000 points (pp. 273–275), with no error bounds.
DICTO, #103 (*The DICTO Yantra*), Theorem 1, gives admissibility.
-/

namespace KulaichevYantra

/-- nine isosceles triangles with a common vertical axis: `t(i+1)` has base depth `b i`, base half-width `w i` and apex
depth `a i` -/
structure Yantra where
  b : Fin 9 → ℝ
  w : Fin 9 → ℝ
  a : Fin 9 → ℝ

/-- the line through two points `(x₁, d₁)` and `(x₂, d₂)`, as coefficients `(A, B, C)` of `A x + B d + C = 0` -/
def lineThrough (x₁ d₁ x₂ d₂ : ℝ) : ℝ × ℝ × ℝ := (d₁ - d₂, x₂ - x₁, x₁ * d₂ - x₂ * d₁)

/-- three lines pass through one point (or are parallel): their coefficient determinant vanishes -/
def Concurrent (l₁ l₂ l₃ : ℝ × ℝ × ℝ) : Prop :=
  l₁.1 * (l₂.2.1 * l₃.2.2 - l₂.2.2 * l₃.2.1) - l₁.2.1 * (l₂.1 * l₃.2.2 - l₂.2.2 * l₃.1) +
    l₁.2.2 * (l₂.1 * l₃.2.1 - l₂.2.1 * l₃.1) = 0

/-- the right leg of `t(i+1)`: from its right corner `(w i, b i)` to its apex `(0, a i)` -/
def Yantra.leg (y : Yantra) (i : Fin 9) : ℝ × ℝ × ℝ := lineThrough (y.w i) (y.b i) 0 (y.a i)

/-- the base line of `t(i+1)` -/
def Yantra.base (y : Yantra) (i : Fin 9) : ℝ × ℝ × ℝ := lineThrough (-y.w i) (y.b i) (y.w i) (y.b i)

/-- a point lies on the circle of diameter 1 through the top point `(0, 0)` -/
def OnCircle (x d : ℝ) : Prop := x ^ 2 + d ^ 2 - d = 0

/-- a point lies in the closed disc -/
def InDisc (x d : ℝ) : Prop := x ^ 2 + d ^ 2 - d ≤ 0

/-- **Huet's conditions** in Chiodo's form (indices are `i - 1` for `ti`): (i) the great triangles t3 and t7 are
inscribed; (ii) seven apexes lie on bases; (iii) nine marma concurrencies and three corner touches (18 marmas and 6 corner
touches with their mirror images), each as three lines (two full leg lines and one full base line) meeting in a point. -/
def Yantra.Huet (y : Yantra) : Prop :=
  -- (i) the great triangles t3 and t7 are inscribed: apexes at the bottom and top points, corners on the circle
  y.a 2 = 1 ∧ y.a 6 = 0 ∧ OnCircle (y.w 2) (y.b 2) ∧ OnCircle (y.w 6) (y.b 6) ∧
  -- (ii) seven apexes on bases: a8 = b1, a6 = b2, a9 = b3, a1 = b6, a5 = b7, a4 = b8, a2 = b9
  y.a 7 = y.b 0 ∧ y.a 5 = y.b 1 ∧ y.a 8 = y.b 2 ∧ y.a 0 = y.b 5 ∧ y.a 4 = y.b 6 ∧ y.a 3 = y.b 7 ∧ y.a 1 = y.b 8 ∧
  -- (iii) the nine marma pairs (leg of p, base of q, leg of r concur):
  --       (1,2,7) (2,3,7) (1,3,8) (1,4,6) (1,5,9) (4,6,9) (2,7,9) (3,7,8) (3,8,9)
  Concurrent (y.leg 0) (y.base 1) (y.leg 6) ∧ Concurrent (y.leg 1) (y.base 2) (y.leg 6) ∧
  Concurrent (y.leg 0) (y.base 2) (y.leg 7) ∧ Concurrent (y.leg 0) (y.base 3) (y.leg 5) ∧
  Concurrent (y.leg 0) (y.base 4) (y.leg 8) ∧ Concurrent (y.leg 3) (y.base 5) (y.leg 8) ∧
  Concurrent (y.leg 1) (y.base 6) (y.leg 8) ∧ Concurrent (y.leg 2) (y.base 6) (y.leg 7) ∧
  Concurrent (y.leg 2) (y.base 7) (y.leg 8) ∧
  --       and the three corner touches (4,4,8) (5,5,6) (2,6,6)
  Concurrent (y.leg 3) (y.base 3) (y.leg 7) ∧ Concurrent (y.leg 4) (y.base 4) (y.leg 5) ∧
  Concurrent (y.leg 1) (y.base 5) (y.leg 5)

/-- **Kulaichev's conditions** (a)–(d): (a) t3 and t7 are congruent; (b) the corners of t1 lie on the circle; (c) the
corners of t9 lie on the circle; (d) the centre `(0, 1/2)` is the incentre of the triangle bounded by the legs of t1 and
the base of t5. -/
def Yantra.Kulaichev (y : Yantra) : Prop :=
  -- (a) t3 and t7 are congruent: equal heights and equal base half-widths
  (y.a 2 - y.b 2 = y.b 6 - y.a 6 ∧ y.w 2 = y.w 6) ∧
  -- (b) the corners of t1 lie on the circle
  OnCircle (y.w 0) (y.b 0) ∧
  -- (c) the corners of t9 lie on the circle
  OnCircle (y.w 8) (y.b 8) ∧
  -- (d) the centre (0, 1/2) is the incentre of the triangle bounded by the legs of t1 and the base of t5: it lies strictly
  --     between that base and the apex of t1, and its distance to the base equals its distance to the leg of t1
  (y.b 4 < 1 / 2 ∧ 1 / 2 < y.a 0 ∧
    1 / 2 - y.b 4 = y.w 0 * (y.a 0 - 1 / 2) / Real.sqrt ((y.a 0 - y.b 0) ^ 2 + y.w 0 ^ 2))

/-- **admissibility** (#103, Theorem 1): bases strictly ordered, half-widths positive, apexes on the correct side
(t1–t5 point down, so their apexes lie below their bases), corners in the closed disc -/
def Yantra.Admissible (y : Yantra) : Prop :=
  (∀ i : Fin 8, y.b i.castSucc < y.b i.succ) ∧ (∀ i, 0 < y.w i) ∧
  (∀ i : Fin 9, (i : ℕ) < 5 → y.b i < y.a i) ∧ (∀ i : Fin 9, 5 ≤ (i : ℕ) → y.a i < y.b i) ∧
  (∀ i, InDisc (y.w i) (y.b i))

/-- **Kulaichev's Śrī Yantra is unique.** -/
theorem kulaichev_unique : ∃! y : Yantra, y.Huet ∧ y.Kulaichev ∧ y.Admissible := by
  obtain ⟨z, hz, hu⟩ := YantraCert.Y.kulaichev_unique
  refine ⟨⟨z.b, z.w, z.a⟩, hz, fun y hy => ?_⟩
  have e := hu ⟨y.b, y.w, y.a⟩ hy
  cases y; cases z; simp only [YantraCert.Y.Yantra.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; rfl

/-- The slope `w7 / b7` of the unique yantra lies in the proved interval `[0.7504382776…, 0.7504387544…]` (width `2⁻²¹`).
#103 (Theorem 10) gives the slope as `0.75043851602221402440…`, a root of its degree-348 polynomial computed outside
Lean; this theorem certifies only the interval, which contains that value. -/
theorem kulaichev_slope (y : Yantra) (h : y.Huet ∧ y.Kulaichev ∧ y.Admissible) :
    (3379673547380287 : ℝ) / 4503599627370496 ≤ y.w 6 / y.b 6 ∧
      y.w 6 / y.b 6 ≤ (3379675694863935 : ℝ) / 4503599627370496 := by
  exact YantraCert.Y.kulaichev_slope ⟨y.b, y.w, y.a⟩ h

/-! ## The other real solution (#103, Theorem 14)

The equations of the yantra above (Huet's conditions, Kulaichev's (a)–(c) and (d) squared) have one other real solution in
the range that admissibility requires, at `w7/b7 = 0.66866…`, and it is not a Śrī Yantra (#103, Theorem 14). It is located in
an exact rational box (every base depth and half-width within `10⁻¹⁰` of the listed 12-decimal value), where it is unique,
by the same Krawczyk test as the yantra. -/

/-- **Kulaichev's conditions with (d) squared**: (a)–(c) as in `Kulaichev`, and (d)'s equation squared,
`(1/2 - b5)² ((a1 - b1)² + w1²) = w1² (a1 - 1/2)²`, without (d)'s two inequalities (#103, Theorem 14: the equation `D = 0`,
"(d) squared") -/
def Yantra.KulaichevSq (y : Yantra) : Prop :=
  (y.a 2 - y.b 2 = y.b 6 - y.a 6 ∧ y.w 2 = y.w 6) ∧ OnCircle (y.w 0) (y.b 0) ∧ OnCircle (y.w 8) (y.b 8) ∧
    (1 / 2 - y.b 4) ^ 2 * ((y.a 0 - y.b 0) ^ 2 + y.w 0 ^ 2) = y.w 0 ^ 2 * (y.a 0 - 1 / 2) ^ 2

/-- the base depths of the other real solution, rounded to 12 decimals -/
def otherB : Fin 9 → ℝ := ![0.015627921539, 0.160204799324, 0.308963358664, 1.451016852898, 0.566924891058,
  1.076125892675, 0.691036641336, 0.822644280379, 0.975716252613]

/-- the half-widths of the other real solution, rounded to 12 decimals -/
def otherW : Fin 9 → ℝ := ![0.124031002605, 0.252682452722, 0.462066014404, 0.43904886432, -0.013815226048,
  -0.03111146266, 0.462066014404, 0.246845721111, 0.153928707525]

/-- the figure lies in the exact rational box of half-width `10⁻¹⁰` around the other real solution (every base depth and
every half-width; the apexes are then fixed by Huet's conditions) -/
def Yantra.NearOther (y : Yantra) : Prop :=
  ∀ i, |y.b i - otherB i| ≤ 1 / 10 ^ 10 ∧ |y.w i - otherW i| ≤ 1 / 10 ^ 10

/-- **The other real solution**: exactly one figure in the box `NearOther` meets Huet's conditions, Kulaichev's (a)–(c) and
(d) squared. -/
theorem kulaichev_other : ∃! y : Yantra, y.Huet ∧ y.KulaichevSq ∧ y.NearOther := by
  obtain ⟨z, hz, hu⟩ := YantraCert.Y.kulaichev_other
  refine ⟨⟨z.b, z.w, z.a⟩, hz, fun y hy => ?_⟩
  have e := hu ⟨y.b, y.w, y.a⟩ hy
  cases y; cases z; simp only [YantraCert.Y.Yantra.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; rfl

/-- Its slope `w7 / b7` lies in the interval `[0.6686560769…, 0.6686565538…]` (width `2⁻²¹`), which holds #103's value
`0.668656315401935…`. -/
theorem kulaichev_other_slope (y : Yantra) (h : y.Huet ∧ y.KulaichevSq ∧ y.NearOther) :
    (752839814785315 : ℝ) / 1125899906842624 ≤ y.w 6 / y.b 6 ∧
      y.w 6 / y.b 6 ≤ (752840351656227 : ℝ) / 1125899906842624 := by
  exact YantraCert.Y.kulaichev_other_slope ⟨y.b, y.w, y.a⟩ h

/-- **It is not a Śrī Yantra**, in the ways #103 lists: `b4 > b5` and `b6 > b7` (bases out of order), `w5 < 0` and `w6 < 0`,
the apex of `t4` above its base (`t4` turned over), corners of `t4` and `t6` outside the disc, and `b5 > 1/2` (the centre is
not inside the bindu, so (d) itself fails); hence it is neither admissible nor a figure with Kulaichev's conditions. -/
theorem kulaichev_other_not_admissible (y : Yantra) (h : y.Huet ∧ y.KulaichevSq ∧ y.NearOther) :
    y.b 4 < y.b 3 ∧ y.b 6 < y.b 5 ∧ y.w 4 < 0 ∧ y.w 5 < 0 ∧ y.a 3 < y.b 3 ∧ ¬ InDisc (y.w 3) (y.b 3) ∧
      ¬ InDisc (y.w 5) (y.b 5) ∧ 1 / 2 < y.b 4 ∧ ¬ y.Admissible ∧ ¬ y.Kulaichev := by
  exact YantraCert.Y.kulaichev_other_not_admissible ⟨y.b, y.w, y.a⟩ h

/-- **Both real solutions**: the yantra (admissible) and the other solution (in the box `NearOther`) are two different
figures that meet Huet's conditions, Kulaichev's (a)–(c) and (d) squared. -/
theorem kulaichev_two_solutions : ∃ y₁ y₂ : Yantra, y₁ ≠ y₂ ∧ (y₁.Huet ∧ y₁.KulaichevSq ∧ y₁.Admissible) ∧
    (y₂.Huet ∧ y₂.KulaichevSq ∧ y₂.NearOther) := by
  obtain ⟨y₁, y₂, hne, h1, h2⟩ := YantraCert.Y.kulaichev_two_solutions
  refine ⟨⟨y₁.b, y₁.w, y₁.a⟩, ⟨y₂.b, y₂.w, y₂.a⟩, ?_, h1, h2⟩
  intro e; apply hne; cases y₁; cases y₂; simp only [Yantra.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; rfl

/-! ## Version 4: the traditional form, and the DICTO Yantra

**The traditional form** (#103, Proposition 11). The 27 sides are closed segments. A *marma* is a point on exactly three
sides that is not a corner, a *sandhi* a point on exactly two sides (two sides cross) that is not a corner. A *region* is a
connected component of the plane minus the sides; its depth is the number of triangles whose interior contains it, and it
is *odd* when its depth is odd. The traditional form: 43 odd regions, all of them triangles, 18 marmas and 24 sandhis.

**Kulaichev's yantra does not have it** (#103, Proposition 11: it has 45 odd regions, 41 of them triangles, and 28
sandhis). Lean certifies 28 distinct sandhis of it, so their number is not 24 (`kulaichev_not_traditional`). Hence no figure
meets Huet's conditions, Kulaichev's (a)–(d), admissibility and the traditional form (`no_classical_traditional`); in the
same words, equal great triangles (Kulaichev's (a)), with Huet's conditions, (b), (c), (d) and admissibility, rule out the
traditional form (`equal_great_not_traditional`).

**The DICTO Yantra** (#103, Theorems 9 and 15). DICTO's Cleo-Antonius condition, his own (#103 §9.1; no earlier source
asks for it), takes the place of Kulaichev's (a): the product of the two great slopes is `uv = 2/φ³`. Its origin in #103:
the slopes of a pair of solids, the icosahedron's face pyramid and its golden-antiprism partner, and the viewpoint maps of
the figure keep the product `uv`. A figure meets Huet's conditions, Kulaichev's (b), (c), (d), this condition and
admissibility (`dicto_exists`); in the exact box `NearDicto` (every base depth and half-width within `10⁻³⁰` of the listed
40-decimal value) it is the only figure with Huet's conditions, (b), (c), (d) and the condition (`dicto_near`), and every
figure there is admissible (`dicto_near_admissible`). Not formalised: that it is the only such figure in the whole range of
admissibility (#103, Theorem 15), and its traditional form (#103, Proposition 11: 43 odd regions, all triangles, 18 marmas,
24 sandhis).
-/

/-- Kulaichev's (a) alone: the great triangles t3 and t7 are congruent (equal heights and equal base half-widths) -/
def Yantra.EqualGreat (y : Yantra) : Prop := y.a 2 - y.b 2 = y.b 6 - y.a 6 ∧ y.w 2 = y.w 6

/-- Kulaichev's (b), (c) and (d), word for word as in `Yantra.Kulaichev`, without (a) -/
def Yantra.KulaichevBCD (y : Yantra) : Prop :=
  OnCircle (y.w 0) (y.b 0) ∧
  OnCircle (y.w 8) (y.b 8) ∧
  (y.b 4 < 1 / 2 ∧ 1 / 2 < y.a 0 ∧
    1 / 2 - y.b 4 = y.w 0 * (y.a 0 - 1 / 2) / Real.sqrt ((y.a 0 - y.b 0) ^ 2 + y.w 0 ^ 2))

/-- **DICTO's Cleo-Antonius condition** (#103 §9.1): the slope `u = w7/b7` of the upper great triangle t7 times the slope
`v = w3/(1 - b3)` of the lower great triangle t3 is `2/φ³` -/
def Yantra.CleoAntonius (y : Yantra) : Prop :=
  (y.w 6 / y.b 6) * (y.w 2 / (1 - y.b 2)) = 2 / Real.goldenRatio ^ 3

/-- the corners of `t(i+1)`, as points `(x, d)`: `0` the left base corner, `1` the right base corner, `2` the apex -/
def Yantra.corner (y : Yantra) (i : Fin 9) : Fin 3 → ℝ × ℝ := ![(-y.w i, y.b i), (y.w i, y.b i), (0, y.a i)]

/-- the sides of the figure, as closed segments: side `(i, 0)` is the base of `t(i+1)` (left to right corner), `(i, 1)`
its right leg (right corner to apex), `(i, 2)` its left leg (left corner to apex) -/
def Yantra.side (y : Yantra) (s : Fin 9 × Fin 3) : Set (ℝ × ℝ) :=
  segment ℝ (y.corner s.1 (![0, 1, 0] s.2)) (y.corner s.1 (![1, 2, 2] s.2))

/-- a point is a corner of one of the nine triangles -/
def Yantra.IsCorner (y : Yantra) (p : ℝ × ℝ) : Prop := ∃ i k, p = y.corner i k

/-- the number of sides through a point -/
noncomputable def Yantra.sidesThrough (y : Yantra) (p : ℝ × ℝ) : ℕ := Set.ncard {s : Fin 9 × Fin 3 | p ∈ y.side s}

/-- the **marmas**: points on exactly three sides that are not corners -/
noncomputable def Yantra.marmas (y : Yantra) : ℕ := Set.ncard {p : ℝ × ℝ | ¬ y.IsCorner p ∧ y.sidesThrough p = 3}

/-- the **sandhis**: points on exactly two sides (two sides cross) that are not corners -/
noncomputable def Yantra.sandhis (y : Yantra) : ℕ := Set.ncard {p : ℝ × ℝ | ¬ y.IsCorner p ∧ y.sidesThrough p = 2}

/-- the union of the 27 sides -/
def Yantra.drawn (y : Yantra) : Set (ℝ × ℝ) := ⋃ s, y.side s

/-- the open interior of `t(i+1)` -/
def Yantra.inside (y : Yantra) (i : Fin 9) : Set (ℝ × ℝ) :=
  interior (convexHull ℝ {y.corner i 0, y.corner i 1, y.corner i 2})

/-- a **region**: a connected component of the plane minus the sides -/
def Yantra.IsRegion (y : Yantra) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ p, p ∉ y.drawn ∧ C = connectedComponentIn (y.drawn)ᶜ p

/-- the depth of a region: the number of triangles whose interior contains it -/
noncomputable def Yantra.depth (y : Yantra) (C : Set (ℝ × ℝ)) : ℕ := Set.ncard {i : Fin 9 | C ⊆ y.inside i}

/-- the **odd regions**: regions inside an odd number of triangles (#103, Proposition 3) -/
def Yantra.oddRegions (y : Yantra) : Set (Set (ℝ × ℝ)) := {C | y.IsRegion C ∧ Odd (y.depth C)}

/-- a set is (the interior of) a triangle -/
def IsTriangle (C : Set (ℝ × ℝ)) : Prop :=
  ∃ p q r : ℝ × ℝ, AffineIndependent ℝ ![p, q, r] ∧ C = interior (convexHull ℝ {p, q, r})

/-- **the traditional form** of the Śrī Yantra: 43 odd regions, all of them triangles, 18 marmas and 24 sandhis -/
def Yantra.Traditional (y : Yantra) : Prop :=
  y.oddRegions.ncard = 43 ∧ (∀ C ∈ y.oddRegions, IsTriangle C) ∧ y.marmas = 18 ∧ y.sandhis = 24

/-- the base depths of the DICTO Yantra, to 40 decimals -/
def dictoB : Fin 9 → ℝ := ![0.0439777261042180994437658890784236468896, 0.2085565871794933429837057478996553446201, 0.3257114052811785164322379986646916934472, 0.3970408583220801209151116308306944088854, 0.4725080774109159342064929306439264722382, 0.576510321707840427511505969737023869726, 0.6842408243369539233363856533514766320382, 0.8099409973266499850177022434287674464549, 0.9682686074586943741422847787587545440601]

/-- the half-widths of the DICTO Yantra, to 40 decimals -/
def dictoW : Fin 9 → ℝ := ![0.2050455698397809164179380825608732073557, 0.2616035704806675086362490680852619481356, 0.4686400385700504698899621660803989888289, 0.1210161838681610040211483491669901764847, 0.0967706733591454515722334263886930103312, 0.1349002827152118827197191572784138815807, 0.4648175111241396496140120214096437431639, 0.2625421450385647485784927907445625615425, 0.1752840873231087099438501978656744533704]

/-- the figure lies in the exact box of half-width `10⁻³⁰` around the DICTO Yantra -/
def Yantra.NearDicto (y : Yantra) : Prop :=
  ∀ i, |y.b i - dictoB i| ≤ 1 / 10 ^ 30 ∧ |y.w i - dictoW i| ≤ 1 / 10 ^ 30

/-- **Kulaichev's yantra does not have the traditional form**: its sandhis are not 24 (Lean certifies 28 distinct ones) -/
theorem kulaichev_not_traditional (y : Yantra) (h : y.Huet ∧ y.Kulaichev ∧ y.Admissible) :
    ¬ y.Traditional ∧ y.sandhis ≠ 24 := by
  exact YantraCert.V4.kulaichev_not_traditional ⟨y.b, y.w, y.a⟩ h

/-- **No figure meets the full classical set**: Huet's conditions, Kulaichev's (a)–(d), admissibility and the traditional
form -/
theorem no_classical_traditional : ¬ ∃ y : Yantra, y.Huet ∧ y.Kulaichev ∧ y.Admissible ∧ y.Traditional := by
  rintro ⟨y, h1, h2, h3, h4⟩
  exact YantraCert.V4.no_classical_traditional ⟨⟨y.b, y.w, y.a⟩, h1, h2, h3, h4⟩

/-- **Equal great triangles rule out the traditional form**, given Huet's conditions, (b), (c), (d) and admissibility -/
theorem equal_great_not_traditional (y : Yantra) (h : y.Huet ∧ y.EqualGreat ∧ y.KulaichevBCD ∧ y.Admissible) :
    ¬ y.Traditional := by
  exact YantraCert.V4.equal_great_not_traditional ⟨y.b, y.w, y.a⟩ h

/-- **The DICTO Yantra exists**: a figure meets Huet's conditions, Kulaichev's (b), (c), (d), DICTO's Cleo-Antonius condition
and admissibility -/
theorem dicto_exists : ∃ y : Yantra, y.Huet ∧ y.KulaichevBCD ∧ y.CleoAntonius ∧ y.Admissible := by
  obtain ⟨z, hz⟩ := YantraCert.V4.dicto_exists
  exact ⟨⟨z.b, z.w, z.a⟩, hz⟩

/-- **The DICTO Yantra is unique in its box**: exactly one figure in `NearDicto` meets Huet's conditions, (b), (c), (d) and
the Cleo-Antonius condition -/
theorem dicto_near : ∃! y : Yantra, y.Huet ∧ y.KulaichevBCD ∧ y.CleoAntonius ∧ y.NearDicto := by
  obtain ⟨z, hz, hu⟩ := YantraCert.V4.dicto_near
  refine ⟨⟨z.b, z.w, z.a⟩, hz, fun y hy => ?_⟩
  have e := hu ⟨y.b, y.w, y.a⟩ hy
  cases y; cases z; simp only [YantraCert.Y.Yantra.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; rfl

/-- every figure in `NearDicto` with those conditions is admissible -/
theorem dicto_near_admissible (y : Yantra) (h : y.Huet ∧ y.KulaichevBCD ∧ y.CleoAntonius ∧ y.NearDicto) :
    y.Admissible := by
  exact YantraCert.V4.dicto_near_admissible ⟨y.b, y.w, y.a⟩ h

end KulaichevYantra
