import PersymmetricExtremals.Chains.SineContinuum.Article
import PersymmetricExtremals.Chains.SineContinuum.MercerClosed
import PersymmetricExtremals.Finite.OddSquares

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory
open scoped Interval
noncomputable section

attribute [local instance] Measure.Subtype.measureSpace

private theorem upsilon_sq_integral (j : ℕ) :
    (∫ t : LegendreInterval, upsilon j t ^ 2) = 1 := by
  have h := real_inner_self_eq_norm_sq (sineHilbertBasis j)
  rw [sineHilbertBasis.orthonormal.1 j, one_pow, L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [sineHilbertBasis_ae j] with t ht
  rw [ht]
  change (upsilon j t)^2 = _ * _
  simp [pow_two]

theorem sineDensity_mass : (∫ t in (0 : ℝ)..1, sineDensity t) = 1 := by
  let f (j : ℕ) (t : LegendreInterval) := (upsilon j t)^2 / mu j
  have hmu (j : ℕ) : 0 < mu j := by unfold mu; positivity
  have hI (j : ℕ) : Integrable (f j) volume := by
    have h₀ : MemLp (fun t : LegendreInterval => sineHilbertBasis j t) 2 volume :=
      MeasureTheory.Lp.memLp (sineHilbertBasis j)
    have h := (memLp_congr_ae (sineHilbertBasis_ae j)).mp h₀
    exact h.integrable_sq.div_const _
  have hnorm (j : ℕ) (t : LegendreInterval) : ‖f j t‖ = f j t :=
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hmu j).le)
  have hfint (j : ℕ) : (∫ t : LegendreInterval, f j t) = 1 / mu j := by
    unfold f
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, upsilon_sq_integral j]
  have hseries : HasSum (fun j : ℕ => 1 / mu j) (1 / 2) := by
    convert odd_reciprocal_squares.mul_left (4 / π ^ 2) using 1
    · funext j
      unfold mu
      have h : (j : ℝ) + 1 / 2 ≠ 0 := by positivity
      field_simp [pi_ne_zero]
      ring
    · field_simp [pi_ne_zero]
      ring
  have hnormsum : Summable (fun j => ∫ t : LegendreInterval, ‖f j t‖) := by
    simp_rw [hnorm, hfint]
    exact hseries.summable
  have hswap := integral_tsum_of_summable_integral_norm hI hnormsum
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  have hpoint : (fun t : LegendreInterval => sineDensity t) =ᵐ[volume]
      (fun t : LegendreInterval => 2 * ∑' j, f j t) := by
    filter_upwards [interval_interior_ae] with t ht
    rw [sineDensity_eq_green ht, (green_mercer_diagonal_closed t.property).tsum_eq]
  rw [integral_congr_ae hpoint, integral_const_mul, ← hswap]
  simp_rw [hfint]
  rw [hseries.tsum_eq]
  norm_num

end
end PersymmetricExtremals.Chains.SineContinuum
