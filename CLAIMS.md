# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
Claims of #103 (*The DICTO Yantra*, DICTO DOI 10.5281/zenodo.24052633) formalised here. Every theorem is stated in
`Challenge.lean` and proved in `Solution.lean` (namespace `KulaichevYantra`), and depends only on `propext`,
`Classical.choice` and `Quot.sound`. Lean counts from 0, #103 from 1 (`y.b 3` is #103's `b4`).

- Theorem 14: exactly one figure meets Huet's conditions in Chiodo's form, Kulaichev's (a)–(d) and admissibility :: classification :: kulaichev_unique :: existence and uniqueness over every 27-tuple of reals (b, w, a), not a check of one figure
- Theorem 14 (Theorem 10's slope): the slope w7/b7 of that figure is 0.7504385160… :: structure :: kulaichev_slope :: for every figure meeting the conditions, the slope lies in an isolating interval of width 2⁻²¹ that holds #103's value
- Theorem 14: the equations (Huet's conditions, (a)–(c), (d) squared) have one other real solution, at w7/b7 = 0.66866… :: construction :: kulaichev_other, kulaichev_other_slope :: a figure is built that meets every equation exactly, and it is the only one among all figures with every base depth and half-width within 10⁻¹⁰ of the listed values; its slope lies in an interval of width 2⁻²¹ that holds 0.668656315401935…
- Theorem 14: that other solution is not a Śrī Yantra (b4 > b5, b6 > b7, w5 < 0, w6 < 0, t4 turned over, corners of t4 and t6 outside the disc, b5 > 1/2) :: impossibility :: kulaichev_other_not_admissible :: every listed failure, for every figure in the box that meets the equations; hence neither admissible nor meeting (d) itself
- Theorem 14: the equations have two real solutions, the yantra and the other one :: construction :: kulaichev_two_solutions :: two different figures, each meeting every equation exactly; one admissible, one in the box

## Not formalised

That the equations have no third real solution in the range that admissibility requires (#103's "exactly one other").
Lean proves both solutions, each unique in its own region (admissibility; the box), not the absence of others elsewhere
in that range. The covering of the charts used for `kulaichev_unique` closes only with the admissibility tests; without
them the equations' own sign tests need about four times as many cells in the main chart alone, the chart variable `ρ` is
unbounded as `u → 1`, and the equations vanish at boundary points of the corner charts. Also not formalised: the slopes as
roots of #103's degree-348 polynomial `f348` (an ideal-membership certificate from the elimination is far beyond what the
kernel can check), and the region count (#103, Proposition 11), which needs a theory of faces of a planar arrangement of
segments that Mathlib does not have.

## Divergences

See `fidelity.divergences` in `formalization.yaml`: the fixed frame, the right half only, triple points as vanishing
determinants on full lines, Kulaichev (a) as congruence, intervals in place of minimal polynomials, and the box in place of
#103's location of the other solution.
