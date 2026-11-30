import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalModeOperator
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory

noncomputable section

private theorem spatialNormalF₂_square_bound {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    (spatialNormalF₂ p)^2≤2+(32/π^2)*p^(-(1/2):ℝ) := by
  have h₀ := (spatialNormal_hypergeometric_ge_one hp).2
  have hBp := (LegendreForm.parameter_value_bounds (Ioo_subset_Ico_self (reflect_mem hp))).2
  change spatialNormalF₂ p≤1-(1/π)*log (1-(1-p)) at hBp
  rw [sub_sub_cancel] at hBp
  have hP : 0<p^(1/4:ℝ) := rpow_pos_of_pos hp.1 _
  have hL := abs_log_mul_self_rpow_lt p (1/4:ℝ) hp.1 hp.2.le (by norm_num)
  rw [abs_mul,abs_of_pos hP] at hL
  have hL' := (lt_div_iff₀ hP).2 hL
  rw [div_eq_mul_inv,← rpow_neg hp.1.le] at hL'
  norm_num at hL'
  have hB : spatialNormalF₂ p≤1+(1/π)*(4*p^(-(1/4):ℝ)) := by
    rw [abs_of_nonpos (log_nonpos hp.1.le hp.2.le)] at hL'
    linarith only [hBp,mul_le_mul_of_nonneg_left hL'.le (by positivity : 0≤1/π)]
  calc
    _ ≤ (1+(1/π)*(4*p^(-(1/4):ℝ)))^2 :=
      pow_le_pow_left₀ (zero_le_one.trans h₀) hB 2
    _ ≤ 2+2*((1/π)*(4*p^(-(1/4):ℝ)))^2 := by
      nlinarith only [sq_nonneg ((1/π)*(4*p^(-(1/4):ℝ))-1)]
    _ = _ := by
      have hPow : (p^(-(1/4):ℝ))^2=p^(-(1/2):ℝ) := by
        rw [← rpow_natCast,← rpow_mul hp.1.le]
        norm_num
      rw [mul_pow,mul_pow,hPow]
      ring

/-- Both squared factors in the normal mode integral are integrable. -/
theorem spatialNormal_F_square_integrable :
    IntegrableOn (fun p => (hypergeometricF p)^2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun p => (spatialNormalF₂ p)^2) (Ioo (0:ℝ) 1) volume := by
  have hBound : IntegrableOn (fun p : ℝ => 2+(32/π^2)*p^(-(1/2):ℝ)) (Ioo 0 1) volume := by
    have h : IntervalIntegrable (fun p : ℝ => p^(-(1/2):ℝ)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h' := ((intervalIntegrable_const (c := (2:ℝ))).add (h.const_mul (32/π^2))).1
    exact h'.mono_set Ioo_subset_Ioc_self
  have hC : ContinuousOn spatialNormalF₂ (Ioo (0:ℝ) 1) := by
    intro p hp
    exact (spatialNormalF₂_hasDerivAt hp).continuousAt.continuousWithinAt
  have hR : IntegrableOn (fun p => (spatialNormalF₂ p)^2) (Ioo (0:ℝ) 1) volume := by
    apply hBound.mono' ((hC.pow 2).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    change ‖(spatialNormalF₂ p)^2‖≤2+(32/π^2)*p^(-(1/2):ℝ)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact spatialNormalF₂_square_bound hp
  refine ⟨?_,hR⟩
  have hR' : IntervalIntegrable (fun p => (spatialNormalF₂ p)^2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hR
  have hL : IntervalIntegrable (fun p => (hypergeometricF p)^2) volume 0 1 := by
    simpa [spatialNormalF₂,sub_sub_cancel] using (hR'.comp_sub_left 1).symm
  exact hL.1.mono_set Ioo_subset_Ioc_self

end
end PersymmetricExtremals.Chains.SineContinuum
