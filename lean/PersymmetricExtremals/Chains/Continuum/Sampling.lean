import PersymmetricExtremals.Chains.Continuum.MeasureOperator
import PersymmetricExtremals.Chains.Sobolev.PackingSpace

namespace PersymmetricExtremals.Chains.Continuum

open MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {α : Type*} [MeasurableSpace α] (σ : Measure α) [IsFiniteMeasure σ]
  (p : α → ℝ) (hp : Measurable p)

include hp

private theorem sample_memLp (u : FeatureSpace) :
    MemLp (fun x => inner ℝ (feature (p x)) u) 2 σ :=
  MemLp.of_bound (((feature_continuous.inner (continuous_const (y := u))).measurable.comp hp).aestronglyMeasurable)
    ‖u‖ (Filter.Eventually.of_forall fun x => by
      simpa only [feature_norm, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (feature (p x)) u)

private def sampleLinear : FeatureSpace →ₗ[ℝ] Lp ℝ 2 σ where
  toFun u := (sample_memLp σ p hp u).toLp (fun x => inner ℝ (feature (p x)) u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(sample_memLp σ p hp (u+v)).coeFn_toLp,
      (sample_memLp σ p hp u).coeFn_toLp, (sample_memLp σ p hp v).coeFn_toLp,
      Lp.coeFn_add ((sample_memLp σ p hp u).toLp _) ((sample_memLp σ p hp v).toLp _)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄]
    change _ = ((sample_memLp σ p hp u).toLp _) x + ((sample_memLp σ p hp v).toLp _) x
    rw [h₂, h₃, inner_add_right]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(sample_memLp σ p hp (c • u)).coeFn_toLp,
      (sample_memLp σ p hp u).coeFn_toLp,
      Lp.coeFn_smul c ((sample_memLp σ p hp u).toLp _)] with x h₁ h₂ h₃
    change _ = (c • (sample_memLp σ p hp u).toLp _) x
    rw [h₁, h₃]
    change _ = c * ((sample_memLp σ p hp u).toLp _) x
    rw [h₂, real_inner_smul_right]

private theorem sampleLinear_ae (u : FeatureSpace) :
    sampleLinear σ p hp u =ᵐ[σ] fun x => inner ℝ (feature (p x)) u :=
  (sample_memLp σ p hp u).coeFn_toLp

/-- Sampling the continuous Sobolev representative at locations in a finite measure. -/
def samplingOperator : FeatureSpace →L[ℝ] Lp ℝ 2 σ :=
  (sampleLinear σ p hp).mkContinuous ‖(memLp_const (1 : ℝ) : MemLp (fun _ : α => (1 : ℝ)) 2 σ).toLp _‖
    (fun u => by
      rw [mul_comm]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [sampleLinear_ae σ p hp u,
        (memLp_const (1 : ℝ) : MemLp (fun _ : α => (1 : ℝ)) 2 σ).coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂, norm_one, mul_one]
      simpa only [feature_norm, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (feature (p x)) u)

theorem samplingOperator_ae (u : FeatureSpace) :
    samplingOperator σ p hp u =ᵐ[σ] fun x => Sobolev.packingRep u (p x) := by
  filter_upwards [sampleLinear_ae σ p hp u] with x hx
  exact hx.trans (Sobolev.packing_reproducing (p x) u)

theorem samplingOperator_gram :
    (samplingOperator σ p hp).adjoint ∘L samplingOperator σ p hp =
      measureOperator (σ.map p) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    measureOperator_inner, integral_map hp.aemeasurable
      ((feature_continuous.inner continuous_const).mul
        (feature_continuous.inner continuous_const)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [sampleLinear_ae σ p hp u, sampleLinear_ae σ p hp v] with x hu hv
  change inner ℝ (sampleLinear σ p hp u x) (sampleLinear σ p hp v x) = _
  rw [hu, hv]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem samplingSynthesis_integrable (f : Lp ℝ 2 σ) :
    Integrable (fun x => f x • feature (p x)) σ := by
  have h := MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp f)
  apply h.norm.mono' ((Lp.aestronglyMeasurable f).smul
    (feature_continuous.comp_aestronglyMeasurable hp.aestronglyMeasurable))
  exact Filter.Eventually.of_forall fun x => by
    change ‖f x • feature (p x)‖ ≤ ‖f x‖
    rw [norm_smul, feature_norm, mul_one]

theorem samplingOperator_adjoint (f : Lp ℝ 2 σ) :
    (samplingOperator σ p hp).adjoint f = ∫ x, f x • feature (p x) ∂σ := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    ← integral_inner (samplingSynthesis_integrable σ p hp f) u]
  apply integral_congr_ae
  filter_upwards [sampleLinear_ae σ p hp u] with x hx
  change inner ℝ (sampleLinear σ p hp u x) (f x) = _
  rw [hx, real_inner_smul_right, real_inner_comm u]
  simp only [RCLike.inner_apply, conj_trivial]

end
end PersymmetricExtremals.Chains.Continuum
