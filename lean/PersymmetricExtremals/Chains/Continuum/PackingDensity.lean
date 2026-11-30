import PersymmetricExtremals.Chains.Continuum.Sampling
import PersymmetricExtremals.Chains.Continuum.GramSpectrum
import PersymmetricExtremals.Chains.Continuum.SpectralIdentification
import PersymmetricExtremals.Chains.Continuum.TraceClassFeature

namespace PersymmetricExtremals.Chains.Continuum

open MeasureTheory Real
open scoped InnerProductSpace ENNReal
noncomputable section

/-- The bounded nonnegative Borel densities of §2.1. -/
structure PackingDensity where
  value : ℝ → ℝ
  measurable : Measurable value
  nonneg : ∀ x, 0 ≤ value x
  integrable : Integrable value
  bounded : ∃ C : ℝ, ∀ x, value x ≤ C

namespace PackingDensity

variable (m : PackingDensity)

def measure : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (m.value x))

instance : IsFiniteMeasure m.measure := by
  constructor
  rw [measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
    m.integrable.aestronglyMeasurable (Filter.Eventually.of_forall m.nonneg)).mpr m.integrable)

abbrev space := Lp ℝ 2 m.measure

def evaluation : FeatureSpace →L[ℝ] m.space :=
  samplingOperator m.measure id measurable_id

def featureGram : FeatureSpace →L[ℝ] FeatureSpace := densityOperator m.value

def kernel : m.space →L[ℝ] m.space := m.evaluation ∘L m.evaluation.adjoint

def energy : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (m.value x ^ (3/2 : ℝ))

theorem energy_eq_real :
    m.energy = ENNReal.ofReal (∫ x, m.value x ^ (3/2 : ℝ)) := by
  obtain ⟨C,hC⟩ := m.bounded
  have he (x : ℝ) : m.value x ^ (3/2 : ℝ) = m.value x * sqrt (m.value x) := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,
      rpow_add' (m.nonneg x) (by norm_num : (1+1/2:ℝ) ≠ 0), rpow_one, ← sqrt_eq_rpow]
  have hI : Integrable (fun x => m.value x ^ (3/2 : ℝ)) := by
    simp_rw [he]
    apply (m.integrable.mul_const (sqrt C)).mono'
      (m.measurable.mul (continuous_sqrt.measurable.comp m.measurable)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖m.value x * sqrt (m.value x)‖ ≤ m.value x * sqrt C
      rw [Real.norm_of_nonneg (mul_nonneg (m.nonneg x) (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hC x)) (m.nonneg x)
  exact (ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun x => rpow_nonneg (m.nonneg x) _)).symm

theorem evaluation_ae (u : FeatureSpace) :
    m.evaluation u =ᵐ[m.measure] Sobolev.packingRep u :=
  samplingOperator_ae _ _ _ _

theorem evaluation_gram : m.evaluation.adjoint ∘L m.evaluation = m.featureGram := by
  unfold evaluation featureGram
  rw [samplingOperator_gram, Measure.map_id, measureOperator, measure, densityOperator,
    integral_withDensity_eq_integral_toReal_smul m.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp_rw [ENNReal.toReal_ofReal (m.nonneg _)]

theorem evaluation_adjoint_rep (f : m.space) (x : ℝ) :
    Sobolev.packingRep (m.evaluation.adjoint f) x =
      ∫ y, exp (-|x-y|) * f y ∂m.measure := by
  rw [← Sobolev.packing_reproducing, evaluation, samplingOperator_adjoint,
    ← integral_inner (samplingSynthesis_integrable m.measure id measurable_id f)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change inner ℝ (feature x) (f y • feature y) = _
    rw [real_inner_smul_right, feature_inner]
    ring

/-- The regular representative of the kernel applied to a weighted L² vector. -/
theorem kernel_ae (f : m.space) :
    m.kernel f =ᵐ[m.measure] fun x => ∫ y, exp (-|x-y|) * f y ∂m.measure := by
  filter_upwards [m.evaluation_ae (m.evaluation.adjoint f)] with x hx
  exact hx.trans (m.evaluation_adjoint_rep f x)

def featureSpectralData : PositiveSpectralData m.featureGram :=
  densitySpectralData m.integrable m.nonneg

def eigenvalue (k : ℕ) : ℝ := m.featureSpectralData.eigenvalue k

def eigenspaceEquiv {μ : ℝ} (hμ : μ ≠ 0) :
    Module.End.eigenspace m.featureGram.toLinearMap μ ≃ₗ[ℝ]
      Module.End.eigenspace m.kernel.toLinearMap μ := by
  rw [← m.evaluation_gram]
  exact gramEigenspaceEquiv m.evaluation.toLinearMap m.evaluation.adjoint.toLinearMap hμ

theorem gram_trace (b : HilbertBasis (ι := ℕ) ℝ FeatureSpace) :
    (traceClassDensityOperator m.value).val = m.featureGram ∧
      TraceClassOperator.trace b (traceClassDensityOperator m.value) = ∫ x, m.value x :=
  ⟨traceClassDensityOperator_val m.integrable, traceClassDensityOperator_trace b m.integrable⟩

end PackingDensity

end
end PersymmetricExtremals.Chains.Continuum
