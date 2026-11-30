import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSummationWeight
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalLegendreBound

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- The integration-by-parts representation for the weighted product of the two Wronskians. -/
theorem spatialNormal_mode_summation_integral (j : ℕ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    let L := legendreValue j
    let W₁ := spatialNormalWronskian hypergeometricF j
    let W₂ := spatialNormalWronskian spatialNormalF₂ j
    let J := spatialNormalSummationWeight
    let F := spatialNormalProduct
    spatialWeight s^4*W₁ s*W₂ s=-(profileFrequency j)^2*
      (spatialWeight s^2*F s*(L s)^2-
        ∫ p in Ioo (0:ℝ) s, (deriv J p)*(L p)^2/F p) := by
  dsimp only
  let L := legendreValue j
  let W₁ := spatialNormalWronskian hypergeometricF j
  let W₂ := spatialNormalWronskian spatialNormalF₂ j
  let J := spatialNormalSummationWeight
  let F := spatialNormalProduct
  let A (p : ℝ) := spatialWeight p^4*W₁ p*W₂ p
  let K (p : ℝ) := (L p)^2/F p
  let G (p : ℝ) := A p+(profileFrequency j)^2*(J p*K p)
  let C (p : ℝ) := deriv J p/F p
  let Q (p : ℝ) := C p*(L p)^2
  have hL : Continuous L := (shifted j).continuous
  have hI : IntegrableOn Q (Ioo (0:ℝ) 1) volume := by
    have hi : IntegrableOn C (Ioo (0:ℝ) 1) volume := spatialNormalSummationWeight_derivative_integrable
    refine hi.norm.mono' (hi.aestronglyMeasurable.mul
      ((hL.pow 2).measurable.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    change ‖C p*(L p)^2‖≤‖C p‖
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self hp)))
  have hI' : IntervalIntegrable (fun p => (profileFrequency j)^2*Q p) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hI.mono_set (Ioo_subset_Ioo_right hs.2.le)).const_mul _
  have hD (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : HasDerivAt G ((profileFrequency j)^2*Q p) p := by
    have hA : HasDerivAt A (-(profileFrequency j)^2*J p*deriv K p) p := by
      refine (spatialNormal_mode_primitive_derivatives j hp).2.2.congr_deriv ?_
      have h := spatialNormal_mode_product_derivative j hp
      dsimp only at h
      unfold J K spatialNormalSummationWeight F spatialNormalProduct L
      linear_combination (-(profileFrequency j)^2*spatialWeight p^2)*h
    have hJ : HasDerivAt J (deriv J p) p :=
      (spatialNormalSummationWeight_hasDerivAt hp).differentiableAt.hasDerivAt
    have hPC : HasDerivAt L ((shifted j).derivative.eval p) p := (shifted j).hasDerivAt p
    have hF := spatialNormalProduct_hasDerivAt hp
    have hK : DifferentiableAt ℝ K p :=
      ((hPC.pow 2).div hF (show F p≠0 by linarith [spatialNormalProduct_ge_one hp])).differentiableAt
    apply (hA.add ((hJ.mul hK.hasDerivAt).const_mul ((profileFrequency j)^2))).congr_deriv
    dsimp only [K,Q,C]
    ring
  have hKProd (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : J p*K p=spatialWeight p^2*F p*(L p)^2 := by
    have hF : F p≠0 := by linarith [spatialNormalProduct_ge_one hp]
    change spatialWeight p^2*(F p)^2*((L p)^2/F p)=_
    field_simp [hF]
  have hT : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hA := (spatialNormal_mode_primitive_limits j).2.2.1
    have hwC : Continuous spatialWeight := by unfold spatialWeight; fun_prop
    have hw := ((hwC.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto
    have hP : Tendsto (fun p => J p*K p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hC : Tendsto (fun _ : ℝ => (4/π)) (𝓝[>] (0:ℝ)) (𝓝 (4/π)) := tendsto_const_nhds
      have h := (hC.mul (hw.mul spatialZOne_left_limit)).mul
        (((hL.pow 2).continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto
      have h' : Tendsto (fun p => (4/π)*(spatialWeight p*spatialZOne p)*(L p)^2)
          (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [mul_zero,zero_mul,Pi.pow_apply] using h
      refine h'.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
      rw [hKProd p hp]
      unfold F spatialNormalProduct spatialZOne spatialNormalF₂
      field_simp [pi_ne_zero]
    have hC : Tendsto (fun _ : ℝ => (profileFrequency j)^2) (𝓝[>] (0:ℝ))
      (𝓝 ((profileFrequency j)^2)) := tendsto_const_nhds
    have h := hA.add (hC.mul hP)
    simpa only [G,A,mul_assoc,mul_zero,add_zero] using h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.1
    (fun p hp => hD p ⟨hp.1,hp.2.trans hs.2⟩) hI' hT
    ((hD s hs).continuousAt.continuousWithinAt (s := Iio s)).tendsto
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hs.1.le,integral_Ioc_eq_integral_Ioo,
    sub_zero] at hFTC
  change (profileFrequency j)^2*(∫ p in Ioo (0:ℝ) s, Q p)=A s+(profileFrequency j)^2*(J s*K s) at hFTC
  rw [hKProd s hs] at hFTC
  have hi : (∫ p in Ioo (0:ℝ) s, Q p)=∫ p in Ioo (0:ℝ) s, deriv J p*(L p)^2/F p := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by unfold Q C; ring
  rw [hi] at hFTC
  linear_combination -hFTC

end
end PersymmetricExtremals.Chains.SineContinuum
