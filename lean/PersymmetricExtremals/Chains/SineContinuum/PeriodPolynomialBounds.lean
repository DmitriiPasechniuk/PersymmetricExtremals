import PersymmetricExtremals.Chains.SineContinuum.PeriodEnclosures

/-! Rational outward bounds for integrating a polynomial with the constant log 2. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Real Set

def periodRatLogLower : ℚ := 6931471/10^7
def periodRatLogUpper : ℚ := 6931472/10^7
def periodRatSqrtLower : ℚ := 141421/10^5
def periodRatSqrtUpper : ℚ := 141422/10^5

theorem period_log_constant_bounds :
    0 ≤ (periodRatLogLower:ℝ) ∧ (periodRatLogLower:ℝ) ≤ log 2 ∧
      log 2 ≤ (periodRatLogUpper:ℝ) := by
  have h := period_log_enclosure
  dsimp only at h
  constructor
  · norm_num [periodRatLogLower]
  · refine ⟨?_,?_⟩
    · simpa [periodRatLogLower] using h.1.le.trans h.2.1
    · simpa [periodRatLogUpper] using h.2.2.1.trans h.2.2.2.le

theorem period_mul_bounds_of_interval {lo x hi c : ℝ} (hl : lo ≤ x) (hu : x ≤ hi) :
    min (c*lo) (c*hi) ≤ c*x ∧ c*x ≤ max (c*lo) (c*hi) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)⟩
  · have hc' := le_of_not_ge hc
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu hc'),
      (mul_le_mul_of_nonpos_left hl hc').trans (le_max_left _ _)⟩

theorem period_sqrt_two_mul_bounds {lo x hi : ℝ} (hl : lo ≤ x) (hu : x ≤ hi) :
    min ((periodRatSqrtLower:ℝ)*lo) ((periodRatSqrtUpper:ℝ)*lo) ≤ sqrt 2*x ∧
    sqrt 2*x ≤ max ((periodRatSqrtLower:ℝ)*hi) ((periodRatSqrtUpper:ℝ)*hi) := by
  have hLo : (periodRatSqrtLower:ℝ) ≤ sqrt 2 := by
    simpa [periodRatSqrtLower] using period_sqrt_two_enclosure.1.le
  have hHi : sqrt 2 ≤ (periodRatSqrtUpper:ℝ) := by
    simpa [periodRatSqrtUpper] using period_sqrt_two_enclosure.2.le
  have hs := sqrt_nonneg (2:ℝ)
  have hlo := period_mul_bounds_of_interval (c:=lo) hLo hHi
  have hhi := period_mul_bounds_of_interval (c:=hi) hLo hHi
  rw [mul_comm lo _,mul_comm lo _,mul_comm lo _] at hlo
  rw [mul_comm hi _,mul_comm hi _,mul_comm hi _] at hhi
  exact ⟨hlo.1.trans (mul_le_mul_of_nonneg_left hl hs),
    (mul_le_mul_of_nonneg_left hu hs).trans hhi.2⟩

end PersymmetricExtremals.Chains.SineContinuum
