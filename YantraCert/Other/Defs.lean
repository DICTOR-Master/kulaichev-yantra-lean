module

public import YantraCert.Defs

@[expose] public section

/-!
# The definitions of the second theorem group of the Challenge, copied word for word into `YantraCert.Y`

`Yantra.KulaichevSq` (Kulaichev's (a)–(c) and (d) squared, the equations of #103's Theorem 14) and `Yantra.NearOther` (the
exact rational box of half-width `10⁻¹⁰` around the other real solution, at `w7/b7 = 0.66865631540…`).
-/

namespace YantraCert.Y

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

end YantraCert.Y
