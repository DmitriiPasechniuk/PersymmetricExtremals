import PersymmetricExtremals.Chains.SineContinuum.FrobeniusMatching

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology
noncomputable section

private theorem parameter_norm {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ‖p‖ < 1 := by
  simpa only [Real.norm_eq_abs, abs_of_pos hp.1] using hp.2

theorem hypergeometricF_logarithmic_tsum {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    π * hypergeometricF (1-p) = ∑' k : ℕ,
      regularCoefficient k * (log 16 - log p - logarithmicCorrection k) * p^k := by
  have hn := parameter_norm hp
  rw [hypergeometricF_logarithmic_series hp, hypergeometricF_regular_series]
  unfold scalarPowerSeries
  rw [← tsum_mul_right, ← (series_summable log_bound hn).tsum_sub
    ((series_summable regular_bound hn).mul_right (log p))]
  apply tsum_congr
  intro k
  unfold logarithmicCoefficient
  ring

theorem hypergeometricF_logarithmic_hasSum {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ =>
      regularCoefficient k * (log 16 - log p - logarithmicCorrection k) * p^k)
      (π * hypergeometricF (1-p)) := by
  rw [hypergeometricF_logarithmic_tsum hp]
  have hn := parameter_norm hp
  apply Summable.hasSum
  apply ((series_summable log_bound hn).sub ((series_summable regular_bound hn).mul_right (log p))).congr
  intro k
  unfold logarithmicCoefficient
  ring

/-- The expansion in the variable `z = 2p` used in Section 6.6. -/
theorem hypergeometricF_logarithmic_halved {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (regularCoefficient k / (2 : ℝ)^k) *
      (5*log 2 + log (1/z) - logarithmicCorrection k) * z^k) (π * hypergeometricF (1-z/2)) := by
  apply (hypergeometricF_logarithmic_hasSum (p := z/2) ⟨by linarith [hz.1], by linarith [hz.2]⟩).congr
  intro s
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  have hlog : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ)^4 by norm_num, log_pow]
    norm_num
  rw [div_pow, hlog, log_div hz.1.ne' (by norm_num), log_div one_ne_zero hz.1.ne', log_one]
  ring

/-- The derivative is the sum obtained by differentiating the regular factors and the
logarithm. The terms from polynomial differentiation are indexed starting at degree one. -/
theorem hypergeometricF_logarithmic_hasDerivAt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let D := fun k : ℕ => (
        ((k : ℝ)+1) * regularCoefficient (k+1) *
          (log 16 - log p - logarithmicCorrection (k+1)) -
        regularCoefficient k / p) * p^k
    Summable D ∧ HasDerivAt (fun x => π * hypergeometricF (1-x)) (∑' k, D k) p := by
  have hn := parameter_norm hp
  have hB := series_summable
    (derivativeCoefficients_bound logarithmicCoefficient logBound 0 logBound_nonneg log_bound) hn
  have hF := series_summable
    (derivativeCoefficients_bound regularCoefficient 1 0 zero_le_one regular_bound) hn
  have hF₀ := series_summable regular_bound hn
  refine ⟨?_, ?_⟩
  · apply ((hB.sub (hF.mul_right (log p))).sub (hF₀.mul_right p⁻¹)).congr
    intro k
    unfold derivativeCoefficients logarithmicCoefficient
    rw [div_eq_mul_inv]
    ring
  have hcoeff : logarithmicSolution.firstDerivative p =
      ∑' k : ℕ, (
        ((k : ℝ)+1) * regularCoefficient (k+1) *
          (log 16 - log p - logarithmicCorrection (k+1)) -
        regularCoefficient k / p) * p^k := by
    change scalarPowerSeries (derivativeCoefficients logarithmicCoefficient) p -
      regularSolution.firstDerivative p * log p - hypergeometricF p / p = _
    rw [hypergeometricF_regular_series]
    change (∑' k, derivativeCoefficients logarithmicCoefficient k * p^k) -
      (∑' k, derivativeCoefficients regularCoefficient k * p^k) * log p -
      (∑' k, regularCoefficient k * p^k) / p = _
    rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_right,
      ← hB.tsum_sub (hF.mul_right (log p)),
      ← (hB.sub (hF.mul_right (log p))).tsum_sub (hF₀.mul_right p⁻¹)]
    apply tsum_congr
    intro k
    unfold derivativeCoefficients logarithmicCoefficient
    ring
  rw [← hcoeff]
  apply (logarithmicSolution.hasDerivAt_value p hp).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.eventually_mem hp] with x hx
  exact hypergeometricF_logarithmic_series hx

end
end PersymmetricExtremals.Chains.SineContinuum
