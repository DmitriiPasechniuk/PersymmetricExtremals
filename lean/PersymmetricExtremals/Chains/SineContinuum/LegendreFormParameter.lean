import PersymmetricExtremals.Jacobi.LegendreCoefficients
import PersymmetricExtremals.Chains.SineContinuum.FrobeniusEquation
import Mathlib.Data.Nat.Choose.Cast

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set
noncomputable section

def parameterFirst := scalarPowerSeries (derivativeCoefficients regularCoefficient)
def parameterSecond :=
  scalarPowerSeries (derivativeCoefficients (derivativeCoefficients regularCoefficient))
def parameterThird :=
  scalarPowerSeries (derivativeCoefficients
    (derivativeCoefficients (derivativeCoefficients regularCoefficient)))

theorem parameter_hasDerivAt {p : ℝ} (hp : ‖p‖ < 1) :
    HasDerivAt hypergeometricF (parameterFirst p) p :=
  F_derivative_series hp

theorem parameterFirst_hasDerivAt {p : ℝ} (hp : ‖p‖ < 1) :
    HasDerivAt parameterFirst (parameterSecond p) p :=
  F_second_derivative_series hp

private theorem first_coefficient_norm (n : ℕ) :
    ‖derivativeCoefficients regularCoefficient n‖ ≤ (1 : ℝ) * ((n : ℝ)+1)^1 := by
  simpa using derivativeCoefficients_bound regularCoefficient 1 0 zero_le_one regular_bound n

private theorem second_coefficient_norm (n : ℕ) :
    ‖derivativeCoefficients (derivativeCoefficients regularCoefficient) n‖ ≤
      (2 : ℝ) * ((n : ℝ)+1)^2 := by
  simpa using derivativeCoefficients_bound (derivativeCoefficients regularCoefficient) 1 1
    zero_le_one first_coefficient_norm n

theorem parameterSecond_hasDerivAt {p : ℝ} (hp : ‖p‖ < 1) :
    HasDerivAt parameterSecond (parameterThird p) p :=
  scalarPowerSeries_hasDerivAt _ 2 2 (by norm_num) second_coefficient_norm hp

theorem parameter_value_bounds {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    1 - (1/4) * log (1-p) ≤ hypergeometricF p ∧
    hypergeometricF p ≤ 1 - (1/π) * log (1-p) := by
  have hnorm : ‖p‖ < 1 := by simpa [Real.norm_of_nonneg hp.1] using hp.2
  have hs := series_summable regular_bound hnorm
  have hlog := hasSum_pow_div_log_of_abs_lt_one (by simpa [Real.norm_eq_abs] using hnorm)
  have hLo := (hlog.mul_left (1/4 : ℝ)).summable.tsum_le_tsum
    (fun (n : ℕ) => show (1/4 : ℝ) * (p ^ (n+1) / ((n : ℝ)+1)) ≤ _ from
      calc
        _ = (1 / (4*((n : ℝ)+1))) * p^(n+1) := by field_simp [show (n:ℝ)+1 ≠ 0 by positivity]
        _ ≤ regularCoefficient (n+1) * p^(n+1) := mul_le_mul_of_nonneg_right
          (by simpa [Nat.cast_succ] using (regularCoefficient_binomial_bounds
            (k := n+1) (Nat.succ_pos n)).1) (pow_nonneg hp.1 _))
    (hs.comp_injective Nat.succ_injective)
  have hHi := (hs.comp_injective Nat.succ_injective).tsum_le_tsum
    (fun n => show regularCoefficient (n+1) * p^(n+1) ≤ (1/π) * (p^(n+1) / ((n:ℝ)+1)) from
      calc
        _ ≤ (1 / (π*((n : ℝ)+1))) * p^(n+1) := mul_le_mul_of_nonneg_right
          (by simpa [Nat.cast_succ] using (regularCoefficient_binomial_bounds
            (k := n+1) (Nat.succ_pos n)).2) (pow_nonneg hp.1 _)
        _ = _ := by field_simp [pi_ne_zero, show (n:ℝ)+1 ≠ 0 by positivity])
    (hlog.mul_left (1/π)).summable
  rw [(hlog.mul_left (1/4 : ℝ)).tsum_eq] at hLo
  rw [(hlog.mul_left (1/π)).tsum_eq] at hHi
  rw [hypergeometricF_regular_series, hs.tsum_eq_zero_add, regularCoefficient_zero, pow_zero, one_mul]
  exact ⟨by linarith only [hLo], by linarith only [hHi]⟩

private theorem first_coefficient_upper (n : ℕ) :
    derivativeCoefficients regularCoefficient n ≤ 1/π := by
  have hm : 0 < (n : ℝ)+1 := by positivity
  have hu := (regularCoefficient_binomial_bounds (k := n+1) (Nat.succ_pos n)).2
  rw [Nat.cast_succ] at hu
  unfold derivativeCoefficients
  calc
    _ ≤ ((n : ℝ)+1) * (1 / (π * ((n : ℝ)+1))) := mul_le_mul_of_nonneg_left hu hm.le
    _ = _ := by field_simp [hm.ne']

private theorem derivative_coefficients_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    ∀ n, 0 ≤ derivativeCoefficients a n := fun n => mul_nonneg (by positivity) (ha (n+1))

theorem parameter_derivative_bounds {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    0 ≤ parameterFirst p ∧ parameterFirst p ≤ (1/π)/(1-p) ∧
    0 ≤ parameterSecond p ∧ parameterSecond p ≤ (1/π)/(1-p)^2 ∧
    0 ≤ parameterThird p ∧ parameterThird p ≤ (2/π)/(1-p)^3 := by
  have hnorm : ‖p‖ < 1 := by simpa [Real.norm_of_nonneg hp.1] using hp.2
  have h₁ := derivative_coefficients_nonneg regularCoefficient_nonneg
  have h₂ := derivative_coefficients_nonneg h₁
  have h₃ := derivative_coefficients_nonneg h₂
  have ht₁ := series_summable first_coefficient_norm hnorm
  have ht₂ := series_summable second_coefficient_norm hnorm
  have ht₃ := series_summable (derivativeCoefficients_bound _ 2 2
    (by norm_num) second_coefficient_norm) hnorm
  have b₁ := (hasSum_choose_mul_geometric_of_norm_lt_one 0 hnorm).mul_left (1/π)
  have b₂ := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_left (1/π)
  have b₃ := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hnorm).mul_left (2/π)
  have he₁ := ht₁.tsum_le_tsum
    (fun n => by
      simpa using mul_le_mul_of_nonneg_right (first_coefficient_upper n) (pow_nonneg hp.1 n))
    b₁.summable
  have he₂ := ht₂.tsum_le_tsum (fun n =>
    show derivativeCoefficients (derivativeCoefficients regularCoefficient) n * p^n ≤
      (1/π)*(((n+1).choose 1 : ℝ)*p^n) from
    calc
      _ ≤ (((n:ℝ)+1)*(1/π))*p^n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (first_coefficient_upper (n+1)) (by positivity))
        (pow_nonneg hp.1 n)
      _ = _ := by rw [Nat.choose_one_right, Nat.cast_succ]; ring) b₂.summable
  have he₃ := ht₃.tsum_le_tsum
    (fun n =>
      show derivativeCoefficients (derivativeCoefficients
          (derivativeCoefficients regularCoefficient)) n * p^n ≤
        (2/π)*(((n+2).choose 2 : ℝ)*p^n) from
      calc
        _ ≤ (((n : ℝ)+1)*((n : ℝ)+2)*(1/π)) * p^n := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp.1 _)
          have hd := mul_le_mul_of_nonneg_left (first_coefficient_upper (n+1+1))
            (show 0 ≤ ((n : ℝ)+1)*((n : ℝ)+2) by positivity)
          change ((n : ℝ)+1) * ((((n+1 : ℕ) : ℝ)+1) *
            derivativeCoefficients regularCoefficient (n+1+1)) ≤ _
          push_cast
          linarith only [hd]
        _ = _ := by
          rw [Nat.cast_choose_two]
          push_cast
          ring)
    b₃.summable
  have he₂' : parameterSecond p ≤ (1/π)/(1-p)^2 := by
    rw [b₂.tsum_eq] at he₂
    simpa [parameterSecond, scalarPowerSeries, div_eq_mul_inv, mul_assoc] using he₂
  have he₃' : parameterThird p ≤ (2/π)/(1-p)^3 := by
    rw [b₃.tsum_eq] at he₃
    simpa [parameterThird, scalarPowerSeries, div_eq_mul_inv, mul_assoc] using he₃
  rw [b₁.tsum_eq] at he₁
  exact ⟨tsum_nonneg (fun n => mul_nonneg (h₁ n) (pow_nonneg hp.1 n)),
    by simpa [parameterFirst, scalarPowerSeries, div_eq_mul_inv, mul_assoc] using he₁,
    tsum_nonneg (fun n => mul_nonneg (h₂ n) (pow_nonneg hp.1 n)), he₂',
    tsum_nonneg (fun n => mul_nonneg (h₃ n) (pow_nonneg hp.1 n)), he₃'⟩

end

end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
