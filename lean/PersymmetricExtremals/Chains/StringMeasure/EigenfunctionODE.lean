import PersymmetricExtremals.Chains.StringMeasure.GroundTransform

namespace PersymmetricExtremals.Chains.StringMeasure

open GroundState MeasureTheory Sobolev Continuum
open scoped InnerProductSpace

noncomputable section

variable (m : PackingDensity)

private theorem source_integrable (u : FeatureSpace) :
    Integrable (fun x => m.value x * packingRep u x) := by
  have hu : Continuous (packingRep u) := continuous_const.mul (H1.continuous_rep u)
  refine (m.integrable.norm.mul_const ‖u‖).mono'
    (m.measurable.mul hu.measurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by
    have h := norm_inner_le_norm (𝕜 := ℝ) (feature x) u
    rw [packing_reproducing, feature_norm, one_mul] at h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem featureEigen_derivative {a : ℝ} (ha : a ≠ 0) {u : FeatureSpace}
    (hu : m.featureGram u = a • u) :
    ∃ d : ℝ → ℝ, (∀ x, HasDerivAt (packingRep u) (d x) x) ∧
      (∀ x y, AbsolutelyContinuousOnInterval d x y) ∧
      (∀ᵐ x, HasDerivAt d ((1 - (2/a)*m.value x)*packingRep u x) x) := by
  let j := fun x => m.value x * packingRep u x / a
  have hj : Integrable j := (source_integrable m u).div_const a
  have hrep : packingRep (convolution j) = packingRep u := by
    funext x
    rw [convolution_rep hj]
    change (∫ y, Real.exp (-|x-y|)*(m.value y*packingRep u y/a)) = _
    simp_rw [← mul_div_assoc, integral_div]
    rw [← m.feature_eigenfunction hu x]
    field_simp
  refine ⟨convolutionSlope j, ?_, convolutionSlope_locallyAC hj, ?_⟩
  · intro x
    rw [← hrep]
    exact convolution_hasDerivAt hj x
  · filter_upwards [convolution_second_derivative_ae hj] with x hx
    rw [hrep] at hx
    apply hx.congr_deriv
    change packingRep u x - 2*(m.value x * packingRep u x / a) =
      (1 - (2/a)*m.value x)*packingRep u x
    ring

def kernelEigenRep (g : m.space) : ℝ → ℝ := packingRep (m.evaluation.adjoint g)

/-- The regular representative of the kernel eigenvector has the
distribution-free pointwise first derivative and the printed equation a.e. -/
theorem kernelEigen_derivative {a : ℝ} (ha : a ≠ 0) {g : m.space} (hg : m.kernel g = a • g) :
    (kernelEigenRep m g =ᵐ[m.measure] fun x => a * g x) ∧
      ∃ d : ℝ → ℝ, (∀ x, HasDerivAt (kernelEigenRep m g) (d x) x) ∧
        (∀ x y, AbsolutelyContinuousOnInterval d x y) ∧
        (∀ᵐ x, HasDerivAt d ((1 - (2/a)*m.value x)*kernelEigenRep m g x) x) := by
  constructor
  · have He := m.evaluation_ae (m.evaluation.adjoint g)
    change m.kernel g =ᵐ[m.measure] kernelEigenRep m g at He
    rw [hg] at He
    exact He.symm.trans (Lp.coeFn_smul a g)
  · apply featureEigen_derivative m ha
    rw [← m.evaluation_gram, ContinuousLinearMap.comp_apply]
    change m.evaluation.adjoint (m.kernel g) = _
    rw [hg, map_smul]

end
end PersymmetricExtremals.Chains.StringMeasure
