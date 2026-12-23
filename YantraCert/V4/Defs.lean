module

public import YantraCert.Defs

@[expose] public section

/-!
# The definitions added in version 4, in the library namespace `YantraCert.Y` (word for word as in the Challenge)

* `Yantra.EqualGreat`: Kulaichev's (a) alone; `Yantra.KulaichevBCD`: Kulaichev's (b), (c), (d), without (a).
* `Yantra.CleoAntonius`: DICTO's condition `uv = 2/φ³` on the two great slopes (#103 §9.1).
* The traditional form: the sides as closed segments, the corners, the marmas (points on exactly three sides, not a
  corner), the sandhis (points on exactly two sides, not a corner), the regions (connected components of the plane minus
  the sides), their depth (how many triangles' interiors contain them), the odd regions, and `Yantra.Traditional`:
  43 odd regions, all triangles, 18 marmas, 24 sandhis.
-/

namespace YantraCert.Y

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

end YantraCert.Y
