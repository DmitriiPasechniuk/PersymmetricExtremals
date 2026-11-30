import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenEnergy
import PersymmetricExtremals.Chains.SineContinuum.SpatialReferenceResidual
import Mathlib.MeasureTheory.Integral.Prod

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open scoped Topology

noncomputable section

theorem continuousOn_interval_of_zero_endpoints (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ioo (0:ℝ) 1)) (h₀ : f 0=0) (h₁ : f 1=0)
    (hL : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) (hR : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0)) :
    ContinuousOn f (Icc (0:ℝ) 1) := by
  intro p hp
  rcases hp.1.eq_or_lt with h|hp₀
  · subst p
    rw [← Ioc_insert_left (by norm_num : (0:ℝ)≤1),continuousWithinAt_insert_self]
    apply ContinuousWithinAt.mono _ Ioc_subset_Ioi_self
    change Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0))
    rwa [h₀]
  · rcases hp.2.eq_or_lt with h|hp₁
    · subst p
      rw [← Ico_insert_right (by norm_num : (0:ℝ)≤1),continuousWithinAt_insert_self]
      apply ContinuousWithinAt.mono _ Ico_subset_Iio_self
      change Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1))
      rwa [h₁]
    · exact ((hf p ⟨hp₀,hp₁⟩).continuousAt (Ioo_mem_nhds hp₀ hp₁)).continuousWithinAt

theorem spatialZOne_continuousOn : ContinuousOn spatialZOne (Icc (0:ℝ) 1) :=
  continuousOn_interval_of_zero_endpoints spatialZOne
    (fun _ hp => (spatialZOne_differentiableAt hp).continuousAt.continuousWithinAt)
    (by simp [spatialZOne,spatialWeight]) (by simp [spatialZOne,spatialWeight])
    spatialZOne_left_limit spatialZOne_right_limit

theorem spatialZOne_continuous : Continuous (fun p : UnitPoint => spatialZOne p) :=
  continuousOn_iff_continuous_domRestrict.mp (spatialZOne_continuousOn.mono Ioo_subset_Icc_self)

theorem spatialZOne_bound : ∃ C : ℝ, ∀ p : UnitPoint, ‖spatialZOne p‖≤C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn spatialZOne_continuousOn.norm).bddAbove
  exact ⟨C,fun p => hC ⟨p,Ioo_subset_Icc_self p.property,rfl⟩⟩

private def spatialProfileKernel (p s : UnitPoint) : ℝ :=
  spatialZOne p*(bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s)^2

private theorem spatialProfileKernel_nonneg (p s : UnitPoint) : 0≤spatialProfileKernel p s :=
  mul_nonneg (spatialZOne_nonneg p.property) (sq_nonneg _)

private theorem spatialProfileKernel_measurable :
    Measurable (fun x : UnitPoint×UnitPoint => spatialProfileKernel x.1 x.2) :=
  (spatialZOne_continuous.measurable.comp measurable_fst).mul (spatialReferenceResidual_measurable.pow_const 2)

private theorem spatialQuadraticProfile_reference (s : UnitPoint) :
    spatialQuadraticProfile s = ∫ p, spatialProfileKernel p s ∂canonicalBridgeMeasure := by
  unfold spatialQuadraticProfile
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change bridgeWeight p*bridgeDiagonal canonicalBridgeMeasure (1/4) p*(spatialCanonicalResidual p s)^2 =
      spatialZOne p*(bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s)^2
    rw [spatialReferenceResidual_eq,spatialZOne_actual]

theorem spatialQuadraticProfile_measurable : Measurable spatialQuadraticProfile := by
  have h := spatialProfileKernel_measurable.stronglyMeasurable.integral_prod_left'
    (μ := canonicalBridgeMeasure)
  rw [show spatialQuadraticProfile = fun s => ∫ p, spatialProfileKernel p s ∂canonicalBridgeMeasure
    from funext spatialQuadraticProfile_reference]
  exact h.measurable

theorem spatialQuadraticProfile_integrable (μ : Measure UnitPoint) [IsFiniteMeasure μ] :
    Integrable spatialQuadraticProfile μ := by
  obtain ⟨C,hC⟩ := spatialZOne_bound
  refine (integrable_const C).mono' spatialQuadraticProfile_measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun s => by
    change ‖spatialQuadraticProfile s‖≤C
    rw [Real.norm_of_nonneg (spatialQuadraticProfile_nonneg s)]
    exact (spatialQuadraticProfile_le_ZOne s).trans (by
      simpa only [Real.norm_of_nonneg (spatialZOne_nonneg s.property)] using hC s)

private theorem spatialProfileKernel_column_integrable (s : UnitPoint) :
    Integrable (fun p => spatialProfileKernel p s) canonicalBridgeMeasure := by
  have hE := (spatialGreenEnergy_identity s.property).1
  have hI : Integrable (fun p : UnitPoint => spatialZOne p*(deriv (spatialDirichletGreen s) p)^2)
      canonicalBridgeMeasure :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).1 hE
  refine (hI.div_const (bridgeWeight s^2)).congr ?_
  filter_upwards [Measure.ae_ne canonicalBridgeMeasure s] with p hp
  have hn : (s:ℝ)≠(p:ℝ) := fun h => hp (Subtype.ext h.symm)
  change spatialZOne p*(deriv (spatialDirichletGreen s) p)^2/bridgeWeight s^2 =
    spatialZOne p*(bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s)^2
  rw [spatialReferenceResidual_eq,spatialCanonicalResidual,
    spatialWeightedResidual_eq_negative_Green_derivative p.property s.property hn,
    div_pow,neg_sq,mul_div_assoc]
  rfl

private theorem spatialProfileKernel_product_integrable (μ : Measure UnitPoint) [IsFiniteMeasure μ] :
    Integrable (fun x : UnitPoint×UnitPoint => spatialProfileKernel x.1 x.2)
      (canonicalBridgeMeasure.prod μ) := by
  refine (integrable_prod_iff' spatialProfileKernel_measurable.aestronglyMeasurable).2
    ⟨ae_of_all _ spatialProfileKernel_column_integrable,(spatialQuadraticProfile_integrable μ).congr ?_⟩
  exact ae_of_all _ fun s => by
    rw [spatialQuadraticProfile_reference]
    apply integral_congr_ae
    exact ae_of_all _ fun p => (Real.norm_of_nonneg (spatialProfileKernel_nonneg p s)).symm

/-- Fubini for the spatial residual kernel, for any of the measures in the linearization. -/
theorem spatialQuadraticProfile_fubini (μ : Measure UnitPoint) [IsFiniteMeasure μ] :
    (∫ p, spatialZOne p*(∫ s, (bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s)^2 ∂μ)
       ∂canonicalBridgeMeasure) = ∫ s, spatialQuadraticProfile s ∂μ := by
  simp_rw [spatialQuadraticProfile_reference,← integral_const_mul]
  exact integral_integral_swap (spatialProfileKernel_product_integrable μ)

theorem spatialQuadraticProfile_fubini_integrable (μ : Measure UnitPoint) [IsFiniteMeasure μ] :
    Integrable (fun p : UnitPoint => spatialZOne p*(∫ s, (bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s)^2 ∂μ))
      canonicalBridgeMeasure := by
  simp_rw [← integral_const_mul]
  exact (spatialProfileKernel_product_integrable μ).integral_prod_left

end
end PersymmetricExtremals.Chains.SineContinuum
