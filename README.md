# Kulaichev's Śrī Yantra is unique (Lean 4 + Mathlib)

Author: DICTO.

## The theorem

Draw a circle of diameter 1 and nine isosceles triangles `t1, …, t9` on one vertical axis, `t1–t5` pointing down and
`t6–t9` pointing up. Ask for the classical conditions of the Śrī Yantra in Huet's form, as given by Chiodo: the two great
triangles are inscribed, seven apexes lie on bases, and the 18 marmas (points where three lines meet) and the 6 corner
touches hold. Add A. P. Kulaichev's four conditions: the two great triangles are congruent, the corners of `t1` and of
`t9` lie on the circle, and the centre of the circle is the incentre of the innermost triangle. Finally ask that the
figure be well formed (admissible, as in DICTO's paper #103): the bases in order, every half-width positive, every apex
on the correct side of its base, and every corner in the disc. Then **exactly one figure exists**, and its slope `w7/b7`
lies in the proved interval [0.7504382776…, 0.7504387544…] (width 2⁻²¹). The value 0.75043851602221402440… given in
#103 (Theorem 10) was computed outside Lean; the Lean proof certifies only the interval, which contains it.

**The other real solution.** #103 (Theorem 14) says that the same equations, with Kulaichev's (d) squared, have
one other real solution in the range of admissibility, at `w7/b7 = 0.66866…`, and that it is not a Śrī Yantra. This is now
proved in Lean by the same Krawczyk method: in an exact rational box (every base depth and half-width within `10⁻¹⁰` of a
listed 12-decimal value) exactly one figure meets Huet's conditions, Kulaichev's (a)–(c) and (d) squared
(`kulaichev_other`); its slope lies in an interval of width 2⁻²¹ that holds 0.668656315401935…
(`kulaichev_other_slope`); and it fails admissibility exactly as #103 lists: `b4 > b5` and `b6 > b7`, `w5 < 0` and
`w6 < 0`, `t4` turned over, corners of `t4` and `t6` outside the disc, and `b5 > 1/2`, so (d) itself fails too
(`kulaichev_other_not_admissible`). `kulaichev_two_solutions` gives both real solutions as two different figures. Not
proved: that the equations have no further real solution in the whole range of admissibility (#103's count); see
`CLAIMS.md`.

**The traditional form and the DICTO Yantra.** The traditional Śrī Yantra has 43 regions inside an odd number of
triangles, all of them triangles, 18 marmas and 24 sandhis (#103, Proposition 11). The Challenge defines these from the
figure: the sides as closed segments, marmas and sandhis as points on exactly three or two sides that are not corners,
regions as connected components of the plane minus the sides. Lean proves:

- Kulaichev's yantra does not have the traditional form: 28 distinct sandhis are certified, so their number is not 24
  (`kulaichev_not_traditional`; #103 counts 45 odd regions, 41 of them triangles, and 28 sandhis);
- so no figure meets Huet's conditions, Kulaichev's (a)–(d), admissibility and the traditional form
  (`no_classical_traditional`), and equal great triangles, with Huet's conditions, (b), (c), (d) and admissibility, rule out
  the traditional form (`equal_great_not_traditional`);
- the DICTO Yantra exists: a figure meets Huet's conditions, Kulaichev's (b), (c), (d), admissibility and DICTO's own
  Cleo-Antonius condition `uv = 2/φ³` on the two great slopes, which takes the place of (a) (`dicto_exists`); it is the only
  such figure in an exact box of half-width `10⁻³⁰`, and every figure there is admissible (`dicto_near`,
  `dicto_near_admissible`).

Not proved in Lean: the region counts (Mathlib has no theory of the faces of a planar arrangement of segments), the
exact numbers of marmas and sandhis (only the 28 certified sandhis of Kulaichev's yantra), hence the traditional form of the
DICTO Yantra; and the uniqueness of the DICTO Yantra in the whole range of admissibility (#103, Theorem 15). See
`CLAIMS.md`.

Kulaichev asked the uniqueness question in 1984 (without the admissibility of #103; the result settles it for
admissible figures) (*Indian Journal of History of Science* 19.3, pp. 284–285). A. Chiodo
(*Comptes Rendus Mathématique* 359, 2021, pp. 381, 387) described it as still open.

- `Challenge.lean`: the statement, with every proof `sorry`.
- `Solution.lean`: the same statement, word for word, with proofs.
- `YantraCert/`: the library behind the proofs:
  - a kernel-evaluated box checker, proved sound, and a certificate of 64,613 rational boxes in 10 charts, checked by
    `decide +kernel`;
  - a Krawczyk box, giving uniqueness by a contraction and existence by Banach's fixed-point theorem from Mathlib;
  - a verified sparse-polynomial normaliser for the identities between the geometry and the certificate;
  - the chart coverings, the case split, and the rebuilt figure;
  - `YantraCert/V4/`: version 4: an interval evaluator for polynomial expressions with rational ends (`IE`, proved
    sound); Krawczyk's test for 18 polynomial equations checked on rationals (`Kraw`); the two systems (Kulaichev's yantra
    and the DICTO Yantra, 18 base depths and half-widths, the apexes fixed by Huet's conditions) with their certificates
    (`Sys`, `DataK`, `DataD`, `CheckK`, `CheckD`, `SlopeK`, `SlopeD`); the figure and its equations (`Fig`, `Exist`); the
    sandhi certificates (`Sandhi`); the theorems (`Main`);
  - `YantraCert/Other/`: the other real solution: a second Krawczyk box (`KBox2`) for the same three equations, the
    construction forced in the box `NearOther` (`Geom`, `GeomSteps`, `Pull`, `Glue`, `Unique`), the rebuilt figure with
    kernel-checked sign certificates on the small box (`KEx*`, `ExistBase`, `Exist`, `ExistFinal`), and the theorems
    (`Main`).
- The modules under `YantraCert/Data` and `YantraCert/Deriv`, `YantraCert/KBoxData.lean` and a few top-level ones are
  generated. Their generators are in the study linked below. In `YantraCert/Other/`, `KBoxData`, `KEx*` and `Exist` are
  generated by adapted copies of the same generators (the box centred at the other solution); `Geom`, `GeomSteps`, `Glue`
  and `ExistFinal` are the corresponding modules of the main proof with the admissibility arguments replaced by the box.
- Build order: the cell certificates under `YantraCert/Data` import one another in six chains, and the heaviest modules of
  `YantraCert/Deriv`, `YantraCert/Exist`, `YantraCert/Other/Exist` and the two Krawczyk checks of `YantraCert/V4` in one chain (plain imports marked "build order
  (memory)"), so that a parallel `lake build` holds only a few of them in memory at once. These imports add no
  hypotheses and change no statement.

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The twelve compared theorems depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Neither `sorry` nor `native_decide` is used. Every Lean file uses the module system.

Controls: six altered statements fail as they must: uniqueness claimed without the box, `w5 > 0` claimed for the other
solution, the yantra's slope interval claimed for it, both solutions claimed admissible, (d) itself in place of (d) squared
(each with the proof of the true statement), and the kernel's sign check of one coordinate test with its centre moved
outside the box. The generator's own control: the Krawczyk test on the same box fails for the system with `G~ + 2⁻²⁰`.

Controls of the version 4 theorems (each fails as it must): the sandhi bound of Kulaichev's yantra used to claim
"not 28 sandhis"; one of its four extra sandhis (sides 10 and 12) claimed as a crossing on the box of the DICTO Yantra;
the Krawczyk check of Kulaichev's yantra with the centre of `b4` moved by 10⁻²⁵ (outside the box of half-width 10⁻³⁰);
the DICTO Yantra claimed to meet (a) as well; and the four extra crossings removed from Kulaichev's list while still
claiming 28. For the two kernel checks the negation is also proved by `decide +kernel`: each check is decided false,
not merely stuck.

## How it was made

DICTO set the question and the order of the work. A Claude Code agent (Claude Opus, Anthropic) wrote the statements, the
proofs and the generators, and ran the checks. `formalization.yaml` (section `automation`) records this in full.

## Related work

- Shared and new. No other Palomar entry shares code with this one. The version 4 modules (`YantraCert/V4`) reuse
  this repository's definitions (`Yantra`, `Huet`, `Kulaichev`, `Admissible`), its generic Krawczyk theorems
  (`YantraCert/Krawczyk.lean`) and `kulaichev_unique`. New in them: the traditional form defined point-set-wise
  (marmas, sandhis, regions, odd regions), Krawczyk boxes for Kulaichev's system and for the Cleo-Antonius system (with
  √5 enclosed to 10⁻⁶⁰), and kernel sign certificates for the sandhis.
- C. S. Rao, *Śrīyantra: A Study of Spherical and Plane Forms*, *IJHS* 33.3 (1998) 203–227. It computes the same figure
  numerically, as Rao's constraints 1, 2, 8, 9, 20, and makes no claim of uniqueness.
- S.-E. Gherbi, *sri-yantra-constraint-engine* (doi:10.5281/zenodo.20617730). It reimplements Rao's constraint system and
  corrects four transcription errata in Rao's printed equations. It makes no uniqueness claim. The statement here uses
  Huet's and Kulaichev's conditions, not Rao's equations.
- `formalization.yaml` lists every source checked, with pages.

## The study

The certificate, its generators, the controls and the full check record are in the study
[studies/2026-11-15-yantra-box-certificate](https://github.com/DICTOR-Master/kaleidohedra/tree/research-fig3/studies/2026-11-15-yantra-box-certificate)
of DICTOR-Master/kaleidohedra (branch `research-fig3`). This repository holds only the Lean project, as assembled by that
study's `scripts/c14_palomar_entry.py`.
The version 4 modules (`YantraCert/V4`), their generators (`g1_kraw.py`, `g2_sandhi.py`), the rhombus scan and the
controls are in the study
[studies/2026-12-23-yantra-v4-five](https://github.com/DICTOR-Master/kaleidohedra/tree/research-fig3/studies/2026-12-23-yantra-v4-five).

`scripts/check-lean-sources.py` and `scripts/verify-comparator.sh` come from Palomar's entry template
(PalomarRegistry). They check the source rules and run `lake comparator` the way Palomar does.

## How to cite and reuse

### How to cite

- **The paper.** DICTO, *The DICTO Yantra: Unique and Traditional, Exact but Not Constructible* (paper #103), Zenodo,
  2026. DICTO DOI: [10.5281/zenodo.24052633](https://doi.org/10.5281/zenodo.24052633) (all versions).
- **The Palomar entry.** PALOMAR-2026-11-17-000006:
  https://palomar-registry.org/entry?id=PALOMAR-2026-11-17-000006
- **The repository commit.** github.com/DICTOR-Master/kulaichev-yantra-lean, at the commit registered on Palomar (shown
  on the entry page).

`CITATION.cff` holds the same data in machine-readable form (GitHub shows it under "Cite this repository").

### What the library offers

The main theorems (namespace `KulaichevYantra` in `Challenge.lean` and `Solution.lean`; the same statements as
`YantraCert.Y.kulaichev_unique` and `YantraCert.Y.kulaichev_slope` in `YantraCert/Main.lean`):

- `kulaichev_unique`: `∃! y : Yantra, y.Huet ∧ y.Kulaichev ∧ y.Admissible`;
- `kulaichev_slope`: for that figure, the slope `w 6 / b 6` (`w7/b7` above) lies in [3379673547380287 / 2⁵², 3379675694863935 / 2⁵²];
- `kulaichev_other`: `∃! y : Yantra, y.Huet ∧ y.KulaichevSq ∧ y.NearOther` (the other real solution, unique in the box);
- `kulaichev_other_slope`: its slope lies in [752839814785315 / 2⁵⁰, 752840351656227 / 2⁵⁰];
- `kulaichev_other_not_admissible`: the failures of admissibility listed above, `¬ y.Admissible` and `¬ y.Kulaichev`;
- `kulaichev_two_solutions`: two different figures meet Huet's conditions, (a)–(c) and (d) squared, one admissible and one
  in the box (same statements in `YantraCert/Other/Main.lean`, namespace `YantraCert.Y`, with `kulaichevSq_of`: (d)
  implies (d) squared).

Definitions (`YantraCert/Defs.lean`, namespace `YantraCert.Y`): `Yantra` (nine triangles by base depth, half-width and
apex depth), `lineThrough`, `Concurrent`, `OnCircle`, `InDisc`, `Yantra.Huet`, `Yantra.Kulaichev`, `Yantra.Admissible`;
in `YantraCert/Other/Defs.lean`: `Yantra.KulaichevSq` ((a)–(c) and (d) squared), `otherB`, `otherW` and `Yantra.NearOther`
(the box around the other solution).

Parts that do not depend on the yantra (namespace `YantraCert`):

- `YantraCert/Krawczyk.lean`: Krawczyk's test in slope form for `F : ι → (ι → ℝ) → ℝ` on a box `InBox c r`, any finite
  index type: `krawczyk_unique` (at most one zero in the box) and `krawczyk_exists` (a zero exists, by Mathlib's
  `ContractingWith.fixedPoint`).
- `YantraCert/Check.lean` (Lean core only), `YantraCert/Sound.lean`, `YantraCert/Cover.lean`: a branch-and-bound
  checker for sign conditions of three-variable polynomials (`NP`, `SP`) on dyadic cells (`Cell`) of the unit cube,
  evaluated by the kernel with natural numbers; soundness `SP.signMono_sound`, `checkTree_sound` and `Chart.good_of_root`.
- `YantraCert/ZPoly.lean`, `YantraCert/ZPolySound.lean`: a sparse polynomial normaliser in three variables with integer
  coefficients (`ZP`), with `ZP.eq_of_eqv`: an identity checked by the kernel holds at every real point.

### How to import it

The library builds with `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2`; a project that requires it should use
the same toolchain and Mathlib. In `lakefile.toml`:

```toml
[[require]]
name = "KulaichevYantra"
git = "https://github.com/DICTOR-Master/kulaichev-yantra-lean.git"
rev = "main"   # or the commit registered on Palomar
```

Then import the modules you need, for example:

```lean
import YantraCert.Krawczyk
import YantraCert.Main
```

### Submission

Submission of new versions to Palomar, when the author decides: <https://submit.palomar-registry.org/>.

### Licence

The Lean code: Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO. The paper #103: CC BY-SA 4.0.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
- *The DICTO Yantra* (#103), the companion paper on this figure. DICTO DOI: [10.5281/zenodo.24052633](https://doi.org/10.5281/zenodo.24052633)
- *Silent Running: Twisted Silence* (#109). DICTO DOI: [10.5281/zenodo.24272473](https://doi.org/10.5281/zenodo.24272473)
- *Walls of Silence: The Walls of the Six Hundred* (#110). DICTO DOI: [10.5281/zenodo.24272477](https://doi.org/10.5281/zenodo.24272477)
- *DICTO: Collected Geometric Works*. DICTO DOI: [10.5281/zenodo.23345699](https://doi.org/10.5281/zenodo.23345699)
- OEIS [A400949](https://oeis.org/A400949): closed non-backtracking walks on the diamond network.
