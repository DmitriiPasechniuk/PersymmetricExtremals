import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! The kernel identity is proved for elements of L2, including x=y.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace

/-- An L2 realization of the exponential Gram kernel: the feature at `x` is
`√2 e^{t-x}` for `t ≤ x` and zero otherwise.
-/
def rawFeature (x : ℝ) : ℝ → ℝ := (Iic x).indicator (fun t => sqrt 2 * exp (t - x))

/-- Measurability: `Measurable (rawFeature x)`. -/
theorem rawFeature_measurable (x : ℝ) : Measurable (rawFeature x) :=
  (by fun_prop : Measurable (fun t : ℝ => sqrt 2 * exp (t - x))).indicator measurableSet_Iic

/-- The identity `rawFeature x t * rawFeature y t = 2 * exp (-x - y) * (Iic (min x y)).indicator
(fun t => exp (2 * t)) t`.
-/
theorem rawFeature_product (x y t : ℝ) : rawFeature x t * rawFeature y t =
    2 * exp (-x - y) * (Iic (min x y)).indicator (fun t => exp (2 * t)) t := by
  by_cases hx : t ≤ x <;> by_cases hy : t ≤ y
  · simp only [rawFeature, indicator_of_mem (show t ∈ Iic x from hx),
      indicator_of_mem (show t ∈ Iic y from hy),
      indicator_of_mem (show t ∈ Iic (min x y) from le_min hx hy)]
    rw [show sqrt 2 * exp (t - x) * (sqrt 2 * exp (t - y)) =
      sqrt 2 ^ 2 * (exp (t - x) * exp (t - y)) by ring,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← exp_add, mul_assoc, ← exp_add]
    congr 2
    ring
  · simp [rawFeature, hx, hy]
  · simp [rawFeature, hx, hy]
  · simp [rawFeature, hx, hy]

/-- Integrability: `Integrable (fun t => rawFeature x t * rawFeature y
t)`.
-/
theorem rawFeature_product_integrable (x y : ℝ) : Integrable (fun t => rawFeature x t * rawFeature y t) := by
  simp_rw [rawFeature_product]
  exact ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) (min x y)).integrable_indicator
    measurableSet_Iic).const_mul _

/-- Each exponential feature is square integrable. -/
theorem rawFeature_memLp (x : ℝ) : MemLp (rawFeature x) 2 volume := by
  apply (memLp_two_iff_integrable_sq (rawFeature_measurable x).aestronglyMeasurable).mpr
  simpa only [pow_two] using rawFeature_product_integrable x x

/-- The feature space `L²(ℝ)`. -/
abbrev FeatureSpace := Lp ℝ 2 (volume : Measure ℝ)
/-- The exponential feature at `x`, as an element of `L²(ℝ)`. -/
def feature (x : ℝ) : FeatureSpace := (rawFeature_memLp x).toLp (rawFeature x)

/-- The `L²` class of the feature agrees almost everywhere with the pointwise feature. -/
theorem feature_coe (x : ℝ) : feature x =ᵐ[volume] rawFeature x := (rawFeature_memLp x).coeFn_toLp

/-- The kernel identity is proved for elements of L2, including x=y.

The identity `inner ℝ (feature x) (feature y) = exp (-|x - y|)`.
-/
theorem feature_inner (x y : ℝ) : inner ℝ (feature x) (feature y) = exp (-|x - y|) := by
  rw [L2.inner_def]
  have he : (fun t => inner ℝ (feature x t) (feature y t)) =ᵐ[volume]
      (fun t => rawFeature x t * rawFeature y t) := by
    filter_upwards [feature_coe x, feature_coe y] with t hx hy
    simp [hx, hy, mul_comm]
  rw [integral_congr_ae he]
  simp_rw [rawFeature_product]
  rw [integral_const_mul, integral_indicator measurableSet_Iic,
    integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2)]
  have hm : -x - y + 2 * min x y = -|x - y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [show 2 * exp (-x - y) * (exp (2 * min x y) / 2) =
      exp (-x - y) * exp (2 * min x y) by ring, ← exp_add, hm]

/-- The identity `‖feature x‖ = 1`. -/
theorem feature_norm (x : ℝ) : ‖feature x‖ = 1 := by
  have h := feature_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  simp only [sub_self, abs_zero, neg_zero, exp_zero] at h
  nlinarith [norm_nonneg (feature x)]

/-- The identity `‖feature x - feature y‖ ^ 2 = 2 * (1 - exp (-|x - y|))`. -/
theorem feature_distance_sq (x y : ℝ) :
    ‖feature x - feature y‖ ^ 2 = 2 * (1 - exp (-|x - y|)) := by
  rw [norm_sub_sq_real, feature_norm, feature_norm, feature_inner]
  ring

/-- The bound `‖feature x - feature y‖ ^ 2 ≤ 2 * |x - y|`. -/
theorem feature_distance_bound (x y : ℝ) : ‖feature x - feature y‖ ^ 2 ≤ 2 * |x - y| := by
  rw [feature_distance_sq]
  linarith [one_sub_le_exp_neg |x - y|]

/-- Continuity: `Continuous feature`. -/
theorem feature_continuous : Continuous feature := by
  apply Metric.continuous_iff.mpr
  intro y ε hε
  refine ⟨ε ^ 2 / 2, by positivity, ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx
  rw [dist_eq_norm]
  have h := feature_distance_bound x y
  nlinarith [norm_nonneg (feature x - feature y)]

/-- The rank-one operator `u ↦ ⟪feature x, u⟫ • feature x`.
-/
def featureProjection (x : ℝ) : FeatureSpace →L[ℝ] FeatureSpace :=
  InnerProductSpace.rankOne ℝ (feature x) (feature x)

/-- The identity `‖featureProjection x‖ = 1`. -/
theorem featureProjection_norm (x : ℝ) : ‖featureProjection x‖ = 1 := by simp [featureProjection, feature_norm]

end
end PersymmetricExtremals.Chains.Continuum
