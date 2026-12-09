import Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

local instance : CharZero Cigler32Field :=
  Algebra.charZero_of_charZero (Polynomial (Polynomial ℚ)) Cigler32Field

private theorem weight_s_ne_zero : cigler32S ≠ 0 := by
  intro h
  apply (Polynomial.X_ne_zero : (Polynomial.X : Polynomial (Polynomial ℚ)) ≠ 0)
  apply IsFractionRing.injective (Polynomial (Polynomial ℚ)) Cigler32Field
  simp [cigler32S] at h

private theorem moment_zero : cigler32Moment 0 = 1 := by
  norm_num [cigler32Moment, Finset.sum_range_succ, Nat.choose]

private theorem moment_one : cigler32Moment 1 = cigler32T := by
  norm_num [cigler32Moment, Finset.sum_range_succ, Nat.choose]

private theorem moment_two : cigler32Moment 2 = cigler32T ^ 2 + 2 * cigler32S := by
  norm_num [cigler32Moment, Finset.sum_range_succ, Nat.choose]

private theorem moment_three : cigler32Moment 3 = cigler32T ^ 3 + 6 * cigler32S * cigler32T := by
  norm_num [cigler32Moment, Finset.sum_range_succ, Nat.choose]
  ring

private theorem coefficient_zero : PowerSeries.coeff 0 (cigler32Series 1) = 1 := by
  simp only [cigler32Series, PowerSeries.coeff_mk, cigler32Hankel, Nat.one_ne_zero,
    false_and, ite_false, and_self, ite_true]
  rw [Matrix.det_fin_zero]
  norm_num

private theorem coefficient_one : PowerSeries.coeff 1 (cigler32Series 1) = cigler32T / 2 := by
  simp only [cigler32Series, PowerSeries.coeff_mk, cigler32Hankel, Nat.one_ne_zero,
    and_false, ite_false]
  rw [Matrix.det_fin_one, Matrix.det_fin_one]
  norm_num [Matrix.of_apply, moment_zero, moment_one]

private theorem coefficient_two :
    PowerSeries.coeff 2 (cigler32Series 1) = (cigler32T ^ 2 - 2 * cigler32S) / 2 := by
  have htwo : (2 : ℕ) ≠ 0 := by decide
  simp only [cigler32Series, PowerSeries.coeff_mk, cigler32Hankel, htwo, and_false,
    ite_false]
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.of_apply, moment_zero, moment_one, moment_two, moment_three]
  field_simp [weight_s_ne_zero]
  ring

private theorem denominator_one : cigler32Denominator 1 =
    1 - C cigler32T * X + C cigler32S * X ^ 2 := by
  norm_num [cigler32Denominator, Finset.prod_range_succ, cigler32Factor, cigler32Lucas]

private theorem quadratic_coefficient :
    PowerSeries.coeff 2
      ((cigler32Denominator 1 : PowerSeries Cigler32Field) * cigler32Series 1) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (cigler32Denominator 1 : PowerSeries Cigler32Field) *
      PowerSeries.coeff j (cigler32Series 1)) 2]
  norm_num [Finset.sum_range_succ, denominator_one, Polynomial.coeff_coe, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    PowerSeries.coeff_X, coefficient_zero, coefficient_one, coefficient_two]
  ring

/-- At `m=1`, the prescribed product with the series has zero quadratic
coefficient, contrary to the printed exact numerator degree `2`. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  obtain ⟨U, series_eq, degree_eq⟩ := conjecture 1
  have hdeg : U.natDegree = 2 := by
    exact degree_eq (by decide)
  have hcoeff := congrArg (PowerSeries.coeff 2) series_eq
  rw [quadratic_coefficient, Polynomial.coeff_coe] at hcoeff
  have hne : U.coeff 2 ≠ 0 := by
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hzero
      simp [hzero] at hdeg)
  exact hne hcoeff.symm
