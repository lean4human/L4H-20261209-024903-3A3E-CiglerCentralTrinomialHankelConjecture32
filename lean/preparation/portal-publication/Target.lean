import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic

/-- The two independent weights `t` and `s` lie in the function field ℚ(t,s). -/
abbrev Cigler32Field := FractionRing (Polynomial (Polynomial ℚ))

noncomputable def cigler32T : Cigler32Field :=
  algebraMap (Polynomial (Polynomial ℚ)) Cigler32Field (Polynomial.C Polynomial.X)

noncomputable def cigler32S : Cigler32Field :=
  algebraMap (Polynomial (Polynomial ℚ)) Cigler32Field Polynomial.X

/-- (3.11). Choose the `2j` nonhorizontal steps and then the `j` down-steps.
These unrestricted bridges have step weights `1`, `s`, and `t` for up, down,
and horizontal steps. The sum also equals `[z^n](1+t*z+s*z^2)^n`. -/
noncomputable def cigler32Moment (n : ℕ) : Cigler32Field :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    (n.choose (2 * j) : Cigler32Field) * ((2 * j).choose j : Cigler32Field) *
      cigler32T ^ (n - 2 * j) * cigler32S ^ j

/-- The shifted Hankel determinants of §3.2, with the exceptional size zero. -/
noncomputable def cigler32Hankel (m n : ℕ) : Cigler32Field :=
  if m = 0 ∧ n = 0 then 1 / 2
  else Matrix.det (Matrix.of fun i j : Fin n => cigler32Moment (m + (i : ℕ) + (j : ℕ)))

/-- The first expression in (3.13). The evaluation of `d₀` gives the equivalent
coefficient `dₘ(n)/(2^n*s^(n.choose 2))`, including at `n = 0`. -/
noncomputable def cigler32Series (m : ℕ) : PowerSeries Cigler32Field :=
  PowerSeries.mk fun n => cigler32Hankel m n / (2 * cigler32Hankel 0 n)

/-- (3.7)–(3.8) in the coefficient field, using the recurrence of the power sums
of the two roots of `z^2-t*z+s`. -/
noncomputable def cigler32Lucas : ℕ → Cigler32Field
  | 0 => 2
  | 1 => cigler32T
  | n + 2 => cigler32T * cigler32Lucas (n + 1) - cigler32S * cigler32Lucas n

/-- (3.9) at `k = 0`, evaluated at `s^j*x`. -/
noncomputable def cigler32Factor (r j : ℕ) : Polynomial Cigler32Field :=
  let y := Polynomial.C (cigler32S ^ j) * Polynomial.X
  if r = 0 then 1 - y
  else 1 - Polynomial.C (cigler32Lucas r) * y + Polynomial.C (cigler32S ^ r) * y ^ 2

/-- The prescribed denominator in (3.14), including the linear middle factor
at even shifts. Its coefficient of degree zero is `1`. -/
noncomputable def cigler32Denominator (m : ℕ) : Polynomial Cigler32Field :=
  ∏ j ∈ Finset.range (m / 2 + 1), cigler32Factor (m - 2 * j) j ^ (1 + j * (m - j))

/-- Cigler's Conjecture 3.2, arXiv:2204.09910v4, p. 13. The formal series
identity (3.14) is multiplied by the prescribed denominator. The displayed
degree is `((m^3 - m + 12) / 6)` for every positive shift `m`. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, ∃ U : Polynomial Cigler32Field,
    (cigler32Denominator m : PowerSeries Cigler32Field) * cigler32Series m =
      (U : PowerSeries Cigler32Field) ∧
    (0 < m → U.natDegree = m.choose 3 + (m - 1).choose 2 + m + 1)
