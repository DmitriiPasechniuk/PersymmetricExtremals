import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelNormalTheorems
import PersymmetricExtremals.Chains.SineContinuum.FerrersBiorthogonality

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- The derivative of the product of the two real-angle modes. -/
def spatialFerrersPairDerivative (n : ℕ) (θ : ℝ) : ℝ :=
  deriv (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) θ

private theorem spatialFerrers_zero_legendre (x : ℝ) : legendre 0 x = 1 :=
  congrFun spatialNormal_legendreValue_zero ((1-x)/2)

private theorem spatialFerrers_sin_derivative_integrable (n : ℕ) :
    IntegrableOn (fun θ => sin θ*spatialFerrersPairDerivative n θ) (Ioo (0:ℝ) π) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).1
  apply (ferrersWeightedPair_integrable 0 n).congr_uIoo
  rw [uIoo_of_le pi_pos.le]
  intro θ hθ
  dsimp only
  rw [ferrersFirstAngle_sq_formula 0 (Ioo_subset_Icc_self hθ),spatialFerrers_zero_legendre]
  simp only [one_pow,mul_one,spatialFerrersPairDerivative]

private theorem spatialFerrers_profile_div_hasSum {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) :
    HasSum (fun j => spatialAbelLegendreCoefficient j * legendre j (cos θ)^2)
      ((sineDensity (θ/π))^2/sin θ) := by
  have ht : θ/π ∈ Ioo (0:ℝ) 1 := ⟨div_pos hθ.1 pi_pos,(div_lt_one₀ pi_pos).2 hθ.2⟩
  have hs : 0<sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h := spatialAbelProfile_actual_angular_hasSum ht
  have hθ' : π*(θ/π)=θ := by field_simp [pi_ne_zero]
  rw [hθ'] at h
  apply (hasSum_mul_left_iff hs.ne').1
  simpa only [spatialAbelLegendreCoefficient,mul_assoc,mul_div_cancel₀ _ hs.ne'] using h

private theorem spatialFerrers_profile_integral_hasSum (n : ℕ) :
    HasSum (fun j => if j=n then -(spatialAbelLegendreCoefficient n/(2*(n:ℝ)+1)) else 0)
      (∫ θ in (0:ℝ)..π, (sineDensity (θ/π))^2*spatialFerrersPairDerivative n θ) := by
  let μ := volume.restrict (Ioo (0:ℝ) π)
  let J (θ : ℝ) := sin θ*spatialFerrersPairDerivative n θ
  let F (j : ℕ) (θ : ℝ) := spatialAbelLegendreCoefficient j * legendre j (cos θ)^2
  have hF (j : ℕ) : Continuous (F j) := by
    have hc : Continuous (fun θ : ℝ => (1-cos θ)/2) :=
      (continuous_const.sub continuous_cos).div_const 2
    exact (((shifted j).continuous.comp hc).pow 2).const_mul _
  have hB (j : ℕ) (θ : ℝ) : ‖F j θ‖≤|spatialAbelLegendreCoefficient j| := by
    let p := (1-cos θ)/2
    have hp : p ∈ Icc (0:ℝ) 1 := by
      dsimp only [p]
      constructor <;> linarith [cos_le_one θ,neg_one_le_cos θ]
    have hL : ‖legendre j (cos θ)‖≤1 := spatialNormal_legendre_norm_le_one j hp
    unfold F
    rw [norm_mul,norm_pow,Real.norm_eq_abs (spatialAbelLegendreCoefficient j)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)
  have h := spatialNormal_hasSum_weighted_integral (μ:=μ) F J
    (fun j => |spatialAbelLegendreCoefficient j|) (spatialFerrers_sin_derivative_integrable n)
    (spatialAbelLegendreCoefficient_summable spatialAbel_profileXi_abs_summable)
    (fun j => (hF j).aestronglyMeasurable) (fun j => ae_of_all _ (hB j))
  have hI : (∫ θ, (∑' j, F j θ)*J θ ∂μ) =
      ∫ θ in (0:ℝ)..π, (sineDensity (θ/π))^2*spatialFerrersPairDerivative n θ := by
    rw [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    change (∑' j, spatialAbelLegendreCoefficient j * legendre j (cos θ)^2) * J θ = _
    rw [(spatialFerrers_profile_div_hasSum hθ).tsum_eq]
    unfold J
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    field_simp [hs.ne']
  have hTerm (j : ℕ) : (∫ θ, F j θ*J θ ∂μ) =
      if j=n then -(spatialAbelLegendreCoefficient n/(2*(n:ℝ)+1)) else 0 := by
    have he : (∫ θ, F j θ*J θ ∂μ) =
        spatialAbelLegendreCoefficient j *
          (∫ θ in (0:ℝ)..π, ferrersFirstAngle j θ^2*spatialFerrersPairDerivative n θ) := by
      rw [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      change F j θ*J θ =
        spatialAbelLegendreCoefficient j*(ferrersFirstAngle j θ^2*spatialFerrersPairDerivative n θ)
      rw [ferrersFirstAngle_sq_formula j (Ioo_subset_Icc_self hθ)]
      unfold F J
      ring
    rw [he]
    simp only [spatialFerrersPairDerivative,ferrersAngle_biorthogonality]
    split_ifs with hj
    · subst j
      ring
    · ring
  simpa only [hI,hTerm] using h

/-- Equation (6.5), obtained by integrating the uniform profile expansion against
the real-angle kernel and using the biorthogonality identity. -/
theorem spatialFerrers_real_side (n : ℕ) :
    (∫ v in (0:ℝ)..1, profileAbelDensity v*legendre n (1-2*v)) =
      -(∫ θ in (0:ℝ)..π, (sineDensity (θ/π))^2*spatialFerrersPairDerivative n θ) := by
  have h := (spatialFerrers_profile_integral_hasSum n).tsum_eq
  simp only [tsum_ite_eq] at h
  rw [← h]
  unfold spatialAbelLegendreCoefficient profileXi
  have hν : 0<profileFrequency n := by unfold profileFrequency; positivity
  have he : 2*(n:ℝ)+1=2*profileFrequency n := by unfold profileFrequency; ring
  rw [he]
  field_simp [pi_ne_zero,hν.ne']

end
end PersymmetricExtremals.Chains.SineContinuum
