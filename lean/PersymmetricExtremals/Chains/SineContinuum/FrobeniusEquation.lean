import PersymmetricExtremals.Chains.SineContinuum.FrobeniusCoefficients
import PersymmetricExtremals.Chains.SineContinuum.ScalarSeriesEquation

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set
noncomputable section

theorem logarithmicCorrection_bounds (n : ℕ) : 0 ≤ logarithmicCorrection n ∧ logarithmicCorrection n ≤ 4 := by
  have hpos (k : ℕ) : 0 ≤ logarithmicCorrection k := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨hpos n, ?_⟩
  cases n with
  | zero => simp [logarithmicCorrection_zero]
  | succ n =>
    suffices h : logarithmicCorrection (n+1) ≤ 4 - 2 / ((n : ℝ)+1) by
      exact h.trans (sub_le_self _ (by positivity))
    induction n with
    | zero => norm_num [logarithmicCorrection_succ, logarithmicCorrection_zero]
    | succ n ih =>
      rw [logarithmicCorrection_succ (n+1)]
      push_cast
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hm : 0 < (n : ℝ) + 1 + 1 := by positivity
      calc
        _ ≤ (4 - 2 / ((n : ℝ)+1)) + 2 / (((n : ℝ)+1+1)*(2*((n : ℝ)+1)+1)) :=
          add_le_add_left ih _
        _ ≤ (4 - 2 / ((n : ℝ)+1)) + 2 / (((n : ℝ)+1)*((n : ℝ)+1+1)) := by
          apply add_le_add_right
          apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hn hm)
          rw [mul_comm ((n : ℝ)+1)]
          exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm.le
        _ = 4 - 2 / ((n : ℝ)+1+1) := by field_simp [hn.ne', hm.ne']; ring

theorem regular_bound (n : ℕ) : ‖regularCoefficient n‖ ≤ (1 : ℝ) * ((n : ℝ)+1)^0 := by
  simp only [pow_zero, mul_one, Real.norm_of_nonneg (regularCoefficient_nonneg n)]
  exact regularCoefficient_le_one n

def logBound : ℝ := log (16 : ℝ) + 4

theorem logBound_nonneg : 0 ≤ logBound := by
  unfold logBound
  have h : 0 ≤ log (16 : ℝ) := log_nonneg (by norm_num)
  positivity

theorem log_bound (n : ℕ) : ‖logarithmicCoefficient n‖ ≤ logBound * ((n : ℝ)+1)^0 := by
  have h := logarithmicCorrection_bounds n
  have hl : 0 ≤ log (16 : ℝ) := log_nonneg (by norm_num)
  simp only [logarithmicCoefficient, norm_mul, Real.norm_of_nonneg (regularCoefficient_nonneg n),
    pow_zero, mul_one, logBound]
  calc
    _ ≤ 1 * ‖log 16 - logarithmicCorrection n‖ :=
      mul_le_mul_of_nonneg_right (regularCoefficient_le_one n) (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

theorem series_summable {a : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (h : ∀ n, ‖a n‖ ≤ C * ((n : ℝ)+1)^d) {p : ℝ} (hp : ‖p‖ < 1) :
    Summable (fun n => a n * p^n) :=
  scalarPowerSeries_summable a C d h
    (show 0 < (‖p‖+1)/2 by positivity) (show (‖p‖+1)/2 < 1 by linarith)
    (show ‖p‖ ≤ (‖p‖+1)/2 by linarith)

private theorem ode_from_polynomial_bounds (a : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ n, ‖a n‖ ≤ C * ((n : ℝ)+1)^0) {p : ℝ} (hp : ‖p‖ < 1) :
    p * (1-p) * scalarPowerSeries (derivativeCoefficients (derivativeCoefficients a)) p +
      (1-2*p) * scalarPowerSeries (derivativeCoefficients a) p -
      (1/4) * scalarPowerSeries a p =
      scalarPowerSeries (fun n =>
        ((n : ℝ)+1)^2 * a (n+1) - ((n : ℝ)+1/2)^2 * a n) p := by
  have hb := derivativeCoefficients_bound a C 0 hC h
  have hc := derivativeCoefficients_bound (derivativeCoefficients a) (C*2^0) 1
    (by positivity) hb
  exact scalarPowerSeries_hypergeometric_equation a p
    (series_summable h hp) (series_summable hb hp) (series_summable hc hp)

theorem F_differential_equation_series {p : ℝ} (hp : ‖p‖ < 1) :
    p * (1-p) * scalarPowerSeries (derivativeCoefficients (derivativeCoefficients regularCoefficient)) p +
      (1-2*p) * scalarPowerSeries (derivativeCoefficients regularCoefficient) p -
      (1/4) * hypergeometricF p = 0 := by
  rw [hypergeometricF_regular_series]
  change _ * _ + _ * _ - (1/4) * scalarPowerSeries regularCoefficient p = _
  rw [ode_from_polynomial_bounds regularCoefficient 1 zero_le_one regular_bound hp]
  have hz (n : ℕ) : ((n : ℝ)+1)^2 * regularCoefficient (n+1) -
      ((n : ℝ)+1/2)^2 * regularCoefficient n = 0 := by
    linear_combination regularCoefficient_succ n
  simp only [hz, scalarPowerSeries, zero_mul, tsum_zero]

theorem F_derivative_series {p : ℝ} (hp : ‖p‖ < 1) :
    HasDerivAt hypergeometricF (scalarPowerSeries (derivativeCoefficients regularCoefficient) p) p := by
  have hF : hypergeometricF = scalarPowerSeries regularCoefficient :=
    funext hypergeometricF_regular_series
  rw [hF]
  exact scalarPowerSeries_hasDerivAt regularCoefficient 1 0 zero_le_one regular_bound hp

theorem F_second_derivative_series {p : ℝ} (hp : ‖p‖ < 1) :
    HasDerivAt (scalarPowerSeries (derivativeCoefficients regularCoefficient))
      (scalarPowerSeries (derivativeCoefficients (derivativeCoefficients regularCoefficient)) p) p :=
  scalarPowerSeries_hasDerivAt _ _ 1 (show 0 ≤ (1 : ℝ) * 2^0 by positivity)
    (derivativeCoefficients_bound regularCoefficient 1 0 zero_le_one regular_bound) hp

theorem logarithmic_differential_equation_series {p : ℝ} (hp : ‖p‖ < 1) :
    p * (1-p) * scalarPowerSeries (derivativeCoefficients (derivativeCoefficients logarithmicCoefficient)) p +
      (1-2*p) * scalarPowerSeries (derivativeCoefficients logarithmicCoefficient) p -
      (1/4) * scalarPowerSeries logarithmicCoefficient p =
      scalarPowerSeries (fun n =>
        2 * (n+1) * regularCoefficient (n+1) - (2*n+1) * regularCoefficient n) p := by
  rw [ode_from_polynomial_bounds logarithmicCoefficient logBound logBound_nonneg log_bound hp]
  congr 1
  funext n
  linear_combination logarithmicCoefficient_recurrence n

theorem logarithmic_derivative_series {p : ℝ} (hp : ‖p‖ < 1) :
    HasDerivAt (scalarPowerSeries logarithmicCoefficient)
      (scalarPowerSeries (derivativeCoefficients logarithmicCoefficient) p) p :=
  scalarPowerSeries_hasDerivAt logarithmicCoefficient logBound 0 logBound_nonneg log_bound hp

theorem logarithmic_second_derivative_series {p : ℝ} (hp : ‖p‖ < 1) :
    HasDerivAt (scalarPowerSeries (derivativeCoefficients logarithmicCoefficient))
      (scalarPowerSeries (derivativeCoefficients (derivativeCoefficients logarithmicCoefficient)) p) p :=
  scalarPowerSeries_hasDerivAt _ _ 1 (mul_nonneg logBound_nonneg (by positivity : (0 : ℝ) ≤ 2^0))
    (derivativeCoefficients_bound logarithmicCoefficient logBound 0 logBound_nonneg log_bound) hp

end
end PersymmetricExtremals.Chains.SineContinuum
