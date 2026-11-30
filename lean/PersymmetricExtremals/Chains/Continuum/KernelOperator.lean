import PersymmetricExtremals.Chains.Continuum.CompactOperator

/-! The factorization gives the printed integral kernel.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- The bound `MemLp (fun x => sqrt (m x)) 2 volume`. -/
theorem sqrtDensity_memLp {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    MemLp (fun x => sqrt (m x)) 2 volume := by
  apply (memLp_two_iff_integrable_sq ?_).mpr
  · simpa only [sq_sqrt (hn _)] using hm
  · exact continuous_sqrt.comp_aestronglyMeasurable hm.aestronglyMeasurable

/-- The square root of the density `m`, as an element of `L²(ℝ)`.
-/
def sqrtDensity {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) : FeatureSpace :=
  (sqrtDensity_memLp hm hn).toLp (fun x => sqrt (m x))

/-- The pointwise evaluation `x ↦ √(m x) ⟪feature x, u⟫`. -/
def rawEvaluation (m : ℝ → ℝ) (u : FeatureSpace) (x : ℝ) : ℝ := sqrt (m x) * inner ℝ (feature x) u

/-- The bound `‖rawEvaluation m u x‖ ≤ ‖u‖ * ‖sqrt (m x)‖`. -/
theorem rawEvaluation_bound (m : ℝ → ℝ) (u : FeatureSpace) (x : ℝ) :
    ‖rawEvaluation m u x‖ ≤ ‖u‖ * ‖sqrt (m x)‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (feature x) u
  rw [feature_norm, one_mul] at h
  simpa only [rawEvaluation, norm_mul, mul_comm] using
    mul_le_mul_of_nonneg_left h (norm_nonneg (sqrt (m x)))

/-- The pointwise evaluation of a feature-space vector is square integrable. -/
theorem rawEvaluation_memLp {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) (u : FeatureSpace) :
    MemLp (rawEvaluation m u) 2 volume := by
  apply (sqrtDensity_memLp hm hn).of_le_mul
  · exact (continuous_sqrt.comp_aestronglyMeasurable hm.aestronglyMeasurable).mul
      (feature_continuous.inner continuous_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (rawEvaluation_bound m u)

/-- The evaluation map `u ↦ √m ⟪feature ·, u⟫` as a linear map on `L²(ℝ)`.
-/
def evaluationLinear {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    FeatureSpace →ₗ[ℝ] FeatureSpace where
  toFun u := (rawEvaluation_memLp hm hn u).toLp (rawEvaluation m u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(rawEvaluation_memLp hm hn (u+v)).coeFn_toLp,
      (rawEvaluation_memLp hm hn u).coeFn_toLp,
      (rawEvaluation_memLp hm hn v).coeFn_toLp, Lp.coeFn_add
        ((rawEvaluation_memLp hm hn u).toLp (rawEvaluation m u))
        ((rawEvaluation_memLp hm hn v).toLp (rawEvaluation m v))] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄]
    change rawEvaluation m (u + v) x = _ + _
    rw [h₂, h₃]
    simp [rawEvaluation, inner_add_right, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(rawEvaluation_memLp hm hn (c • u)).coeFn_toLp,
      (rawEvaluation_memLp hm hn u).coeFn_toLp,
      Lp.coeFn_smul c ((rawEvaluation_memLp hm hn u).toLp (rawEvaluation m u))] with x h₁ h₂ h₃
    change _ = (c • ((rawEvaluation_memLp hm hn u).toLp (rawEvaluation m u))) x
    rw [h₁, h₃]
    change rawEvaluation m (c • u) x = c * _
    rw [h₂]
    simp [rawEvaluation, real_inner_smul_right, mul_left_comm]

/-- The bound `‖evaluationLinear hm hn u‖ ≤ ‖sqrtDensity hm hn‖ * ‖u‖`. -/
theorem evaluationLinear_bound {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) (u : FeatureSpace) :
    ‖evaluationLinear hm hn u‖ ≤ ‖sqrtDensity hm hn‖ * ‖u‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(rawEvaluation_memLp hm hn u).coeFn_toLp,
    (sqrtDensity_memLp hm hn).coeFn_toLp] with x hu hr
  change ‖((rawEvaluation_memLp hm hn u).toLp (rawEvaluation m u)) x‖ ≤
    ‖u‖ * ‖((sqrtDensity_memLp hm hn).toLp (fun x => sqrt (m x))) x‖
  rw [hu, hr]
  exact rawEvaluation_bound m u x

/-- The evaluation map as a bounded operator on `L²(ℝ)`, with norm at most `‖√m‖`.
-/
def evaluationOperator {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    FeatureSpace →L[ℝ] FeatureSpace :=
  (evaluationLinear hm hn).mkContinuous ‖sqrtDensity hm hn‖ (evaluationLinear_bound hm hn)

/-- The evaluation operator agrees almost everywhere with the pointwise evaluation. -/
theorem evaluationOperator_coe {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) (u : FeatureSpace) :
    evaluationOperator hm hn u =ᵐ[volume] rawEvaluation m u := (rawEvaluation_memLp hm hn u).coeFn_toLp

/-- The identity `inner ℝ (evaluationOperator hm hn u) (evaluationOperator hm hn v) = inner ℝ u
(densityOperator m v)`.
-/
theorem evaluationOperator_inner {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x)
    (u v : FeatureSpace) : inner ℝ (evaluationOperator hm hn u) (evaluationOperator hm hn v) =
      inner ℝ u (densityOperator m v) := by
  rw [L2.inner_def, densityOperator_inner hm]
  apply integral_congr_ae
  filter_upwards [evaluationOperator_coe hm hn u, evaluationOperator_coe hm hn v] with x hu hv
  rw [hu, hv]
  simp only [rawEvaluation, RCLike.inner_apply, conj_trivial]
  calc
    _ = sqrt (m x)^2 * (inner ℝ (feature x) u * inner ℝ (feature x) v) := by ring
    _ = _ := by rw [sq_sqrt (hn x)]

/-- `A* A` is the Bochner feature operator.

The identity `(evaluationOperator hm hn).adjoint ∘L evaluationOperator hm hn =
densityOperator m`.
-/
theorem evaluationOperator_adjoint_comp {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    (evaluationOperator hm hn).adjoint ∘L evaluationOperator hm hn = densityOperator m := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, evaluationOperator_inner]

/-- The Birman--Schwinger operator on L2(dx), defined by its Gram factorization. -/
def kernelOperator {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) : FeatureSpace →L[ℝ] FeatureSpace :=
  evaluationOperator hm hn ∘L (evaluationOperator hm hn).adjoint

/-- The kernel operator is positive. -/
theorem kernelOperator_positive {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x) :
    (kernelOperator hm hn).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint _

/-- Integrability: `Integrable (fun x => sqrt (m x) * f x)`. -/
theorem synthesis_coefficient_integrable {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x)
    (f : FeatureSpace) : Integrable (fun x => sqrt (m x) * f x) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (sqrtDensity hm hn) f).congr
  filter_upwards [(sqrtDensity_memLp hm hn).coeFn_toLp] with x hx
  change inner ℝ (((sqrtDensity_memLp hm hn).toLp (fun x => sqrt (m x))) x) (f x) = _
  rw [hx]
  simp [RCLike.inner_apply, mul_comm]

/-- Integrability: `Integrable (fun x => (sqrt (m x) * f x) • feature
x)`.
-/
theorem synthesis_integrable {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x)
    (f : FeatureSpace) : Integrable (fun x => (sqrt (m x) * f x) • feature x) := by
  apply (synthesis_coefficient_integrable hm hn f).norm.mono'
  · exact ((continuous_sqrt.comp_aestronglyMeasurable hm.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)).smul feature_continuous.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x => by simp [norm_smul, feature_norm])

/-- The adjoint is synthesis integral, on the L2 classes.

The identity `(evaluationOperator hm hn).adjoint f = ∫ x, (sqrt (m x) * f x) • feature x`.
-/
theorem evaluationOperator_adjoint_apply {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x)
    (f : FeatureSpace) : (evaluationOperator hm hn).adjoint f =
      ∫ x, (sqrt (m x) * f x) • feature x := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    ← integral_inner (synthesis_integrable hm hn f) u]
  apply integral_congr_ae
  filter_upwards [evaluationOperator_coe hm hn u] with x hx
  rw [hx]
  simp only [rawEvaluation, RCLike.inner_apply, conj_trivial, real_inner_smul_right]
  rw [real_inner_comm u (feature x)]
  ring

/-- The factorization gives the printed integral kernel:
`kernelOperator hm hn f =ᵐ[volume] (fun x => sqrt (m x) * ∫ y,
exp (-|x-y|) * sqrt (m y) * f y)`.
-/
theorem kernelOperator_coe {m : ℝ → ℝ} (hm : Integrable m) (hn : ∀ x, 0 ≤ m x)
    (f : FeatureSpace) : kernelOperator hm hn f =ᵐ[volume]
      (fun x => sqrt (m x) * ∫ y, exp (-|x-y|) * sqrt (m y) * f y) := by
  filter_upwards [evaluationOperator_coe hm hn ((evaluationOperator hm hn).adjoint f)] with x hx
  change (evaluationOperator hm hn ((evaluationOperator hm hn).adjoint f)) x = _
  rw [hx, rawEvaluation, evaluationOperator_adjoint_apply,
    ← integral_inner (synthesis_integrable hm hn f) (feature x)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    change inner ℝ (feature x) ((sqrt (m y) * f y) • feature y) = _
    rw [real_inner_smul_right, feature_inner]
    ring)

end
end PersymmetricExtremals.Chains.Continuum
