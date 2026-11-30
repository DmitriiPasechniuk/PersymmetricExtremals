import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalSummationWeight
import PersymmetricExtremals.Chains.SineContinuum.SpatialZBounds

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open scoped Topology Interval

noncomputable section

/-- The final integral of the summation weight in the Wronskian identity. -/
theorem spatialNormal_weighted_integral {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    let J := spatialNormalSummationWeight
    let G (p : ℝ) := spatialWeight p*spatialNormalProduct p
    IntegrableOn (fun p => deriv J p*G p) (Ioo (0:ℝ) s) volume ∧
    (∫ p in Ioo (0:ℝ) s, deriv J p*G p)=(2/3)*(G s)^3 := by
  dsimp only
  let J := spatialNormalSummationWeight
  let F := spatialNormalProduct
  let G (p : ℝ) := spatialWeight p*F p
  let C (p : ℝ) := deriv J p/F p
  let U (p : ℝ) := spatialWeight p*(F p)^2
  let V (p : ℝ) := (2/3)*(G p)^3
  have hBound : ∃ B : ℝ, ∀ p∈Ioo (0:ℝ) 1, ‖U p‖≤B := by
    obtain ⟨A,hA⟩ := spatialZ_bound
    refine ⟨A/(π^2/16),?_⟩
    intro p hp
    let u : UnitPoint := ⟨p,hp⟩
    have h := hA u
    have he : spatialZ u=(π^2/16)*U p := by
      rw [spatialNormal_Z_formula u]
      dsimp only [u,U,F,spatialNormalProduct]
      ring
    rw [he] at h
    rw [norm_mul,Real.norm_of_nonneg (show 0≤π^2/16 by positivity)] at h
    exact (le_div_iff₀ (show 0<π^2/16 by positivity)).2 (by linarith [h,mul_comm ‖U p‖ (π^2/16)])
  have hU : ContinuousOn U (Ioo (0:ℝ) 1) := by
    have hW : ContinuousOn spatialWeight (Ioo (0:ℝ) 1) :=
      fun _ hp => (spatialWeight_derivative_formula hp).continuousAt.continuousWithinAt
    have hF : ContinuousOn F (Ioo (0:ℝ) 1) :=
      fun _ hp => (spatialNormalProduct_hasDerivAt hp).continuousAt.continuousWithinAt
    exact hW.mul (hF.pow 2)
  have hC : IntegrableOn C (Ioo (0:ℝ) 1) volume := spatialNormalSummationWeight_derivative_integrable
  have hI : IntegrableOn (fun p => deriv J p*G p) (Ioo (0:ℝ) 1) volume := by
    obtain ⟨B,hB⟩ := hBound
    have hM : IntegrableOn (fun p => C p*U p) (Ioo (0:ℝ) 1) volume := by
      refine (hC.norm.const_mul B).mono' (hC.aestronglyMeasurable.mul
        (hU.aestronglyMeasurable measurableSet_Ioo)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      change ‖C p*U p‖≤B*‖C p‖
      rw [norm_mul,mul_comm (‖C p‖)]
      exact mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg _)
    refine hM.congr ((ae_restrict_mem measurableSet_Ioo).mono fun p hp => ?_)
    have hF : F p≠0 := by linarith [spatialNormalProduct_ge_one hp]
    dsimp only [C,U,G]
    field_simp [hF]
  have hD (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : HasDerivAt V (deriv J p*G p) p := by
    have hG : DifferentiableAt ℝ G p :=
      ((spatialWeight_derivative_formula hp).mul (spatialNormalProduct_hasDerivAt hp)).differentiableAt
    have hEq : J=G^2 := by
      funext q
      dsimp only [J,G,spatialNormalSummationWeight,Pi.pow_apply]
      ring
    have hJ : HasDerivAt J (2*G p*deriv G p) p := by
      rw [hEq]
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using hG.hasDerivAt.pow 2
    rw [hJ.deriv]
    have h : HasDerivAt V _ p := (hG.hasDerivAt.pow 3).const_mul (2/3)
    apply h.congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub]
    ring
  have he : G=fun p => (4/π)*spatialZOne p := by
    funext p
    dsimp only [G,F,spatialNormalProduct,spatialNormalF₂,spatialZOne]
    field_simp [pi_ne_zero]
  have hV : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hC : Tendsto (fun _ : ℝ => 4/π) (𝓝[>] (0:ℝ)) (𝓝 (4/π)) := tendsto_const_nhds
    have hG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rw [he]
      simpa only [mul_zero] using hC.mul spatialZOne_left_limit
    have hK : Tendsto (fun _ : ℝ => (2/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (2/3)) := tendsto_const_nhds
    simpa only [V,zero_pow (by norm_num : (3:ℕ)≠0),mul_zero] using hK.mul (hG.pow 3)
  have hIₛ : IntegrableOn (fun p => deriv J p*G p) (Ioo (0:ℝ) s) volume :=
    hI.mono_set (Ioo_subset_Ioo_right hs.2.le)
  have hIₜ : IntervalIntegrable (fun p => deriv J p*G p) volume 0 s := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,integrableOn_Ioc_iff_integrableOn_Ioo]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.1
    (fun p hp => hD p ⟨hp.1,hp.2.trans hs.2⟩) hIₜ hV
    ((hD s hs).continuousAt.continuousWithinAt (s := Iio s)).tendsto
  refine ⟨hIₛ,?_⟩
  simpa only [V,G,F,sub_zero,intervalIntegral.integral_of_le hs.1.le,integral_Ioc_eq_integral_Ioo] using h

end
end PersymmetricExtremals.Chains.SineContinuum
