import PersymmetricExtremals.Chains.GroundState.KernelGround
import PersymmetricExtremals.Chains.GroundState.ConvolutionRegularity

namespace PersymmetricExtremals.Chains.GroundState

open MeasureTheory Real Set Continuum Sobolev
open scoped InnerProductSpace
noncomputable section

/-- A solution of `-u'' + (1 - κ m) u = 0` for a bounded Borel density.
The first derivative is locally absolutely continuous and the equation holds almost everywhere. -/
structure SolvesGroundEquation (m : PackingDensity) (u : ℝ → ℝ) : Prop where
  derivative : ∃ d : ℝ → ℝ,
    (∀ x, HasDerivAt u (d x) x) ∧
    (∀ a b, AbsolutelyContinuousOnInterval d a b) ∧
    ∀ᵐ x, HasDerivAt d ((1 - coupling m * m.value x) * u x) x

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x)

/-- The positive eigenfunction of the weighted kernel. -/
def kernelGround : m.space := Classical.choose (ground_eigenfunction_exists m hm)

theorem kernelGround_properties :
    kernelGround m hm ≠ 0 ∧ m.kernel (kernelGround m hm) = m.eigenvalue 0 • kernelGround m hm ∧
    (∀ x, 0 < packingRep (m.evaluation.adjoint (kernelGround m hm)) x) ∧
    m.featureGram (m.evaluation.adjoint (kernelGround m hm)) =
      m.eigenvalue 0 • m.evaluation.adjoint (kernelGround m hm) :=
  Classical.choose_spec (ground_eigenfunction_exists m hm)

/-- The Sobolev ground state represented by the convolution of the preceding eigenfunction. -/
def groundVector : H1 := m.evaluation.adjoint (kernelGround m hm)

def ground : ℝ → ℝ := packingRep (groundVector m hm)

theorem ground_positive (x : ℝ) : 0 < ground m hm x :=
  (kernelGround_properties m hm).2.2.1 x

theorem groundVector_eigen :
    m.featureGram (groundVector m hm) = m.eigenvalue 0 • groundVector m hm :=
  (kernelGround_properties m hm).2.2.2

theorem ground_convolution (x : ℝ) :
    ground m hm x = ∫ y, exp (-|x-y|) * kernelGround m hm y ∂m.measure :=
  m.evaluation_adjoint_rep _ x

theorem ground_ae :
    ground m hm =ᵐ[m.measure] fun x => m.eigenvalue 0 * kernelGround m hm x := by
  have h := m.evaluation_ae (groundVector m hm)
  change m.kernel (kernelGround m hm) =ᵐ[m.measure] ground m hm at h
  rw [(kernelGround_properties m hm).2.1] at h
  have hsmul := Lp.coeFn_smul (m.eigenvalue 0) (kernelGround m hm)
  filter_upwards [h,hsmul] with x hx hy
  change (m.eigenvalue 0 • kernelGround m hm) x = ground m hm x at hx
  change (m.eigenvalue 0 • kernelGround m hm) x = m.eigenvalue 0 * kernelGround m hm x at hy
  exact hx.symm.trans hy

private theorem packingRep_abs_le (u : H1) (x : ℝ) : |packingRep u x| ≤ ‖u‖ := by
  rw [← packing_reproducing]
  simpa only [Real.norm_eq_abs, feature_norm, one_mul] using
    norm_inner_le_norm (𝕜 := ℝ) (feature x) u

private theorem source_integrable (u : H1) :
    Integrable (fun y => m.value y * packingRep u y) := by
  have hcont : Continuous (packingRep u) := continuous_const.mul (H1.continuous_rep u)
  apply (m.integrable.norm.mul_const ‖u‖).mono'
    (m.measurable.mul hcont.measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    change ‖m.value y * packingRep u y‖ ≤ ‖m.value y‖ * ‖u‖
    rw [norm_mul, Real.norm_eq_abs (packingRep u y)]
    exact mul_le_mul_of_nonneg_left (packingRep_abs_le u y) (norm_nonneg _))

theorem ground_equation : SolvesGroundEquation m (ground m hm) := by
  let μ := m.eigenvalue 0
  let u := groundVector m hm
  let j := fun x => m.value x * packingRep u x / μ
  have hμ : 0 < μ := (feature_top_attained m hm).1
  have hj : Integrable j := (source_integrable m u).div_const μ
  have hrep : packingRep (convolution j) = ground m hm := by
    funext x
    rw [convolution_rep hj]
    change (∫ y, exp (-|x-y|) * (m.value y * packingRep u y / μ)) = packingRep u x
    simp_rw [← mul_div_assoc, integral_div]
    rw [← m.feature_eigenfunction (groundVector_eigen m hm) x]
    apply (div_eq_iff hμ.ne').mpr
    ring
  refine ⟨convolutionSlope j, ?_, convolutionSlope_locallyAC hj, ?_⟩
  · intro x
    rw [← hrep]
    exact convolution_hasDerivAt hj x
  · filter_upwards [convolution_second_derivative_ae hj] with x hx
    rw [hrep] at hx
    convert hx using 1
    change (1 - (2 / μ) * m.value x) * packingRep u x =
      packingRep u x - 2 * (m.value x * packingRep u x / μ)
    ring

/-- The coefficient of `exp x` on the left of the support. -/
def leftCoefficient : ℝ :=
  (∫ y, exp (-y) * (m.value y * ground m hm y)) / m.eigenvalue 0

/-- The coefficient of `exp (-x)` on the right of the support. -/
def rightCoefficient : ℝ :=
  (∫ y, exp y * (m.value y * ground m hm y)) / m.eigenvalue 0

theorem ground_left {A : ℝ} (hA : ∀ y < A, m.value y = 0) {x : ℝ} (hx : x ≤ A) :
    ground m hm x = leftCoefficient m hm * exp x := by
  have hμ := (feature_top_attained m hm).1.ne'
  have ht :
      m.eigenvalue 0 * ground m hm x =
        exp x * ∫ y, exp (-y) * (m.value y * ground m hm y) := by
    rw [show m.eigenvalue 0 * ground m hm x = _ from
      m.feature_eigenfunction (groundVector_eigen m hm) x, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    change exp (-|x-y|) * (m.value y * ground m hm y) =
      exp x * (exp (-y) * (m.value y * ground m hm y))
    by_cases hy : A ≤ y
    · rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)), neg_neg, sub_eq_add_neg, exp_add]
      ring
    · simp [hA y (lt_of_not_ge hy)]
  unfold leftCoefficient
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hμ).mpr
  rw [mul_comm (ground m hm x), ht, mul_comm]

theorem ground_right {B : ℝ} (hB : ∀ y > B, m.value y = 0) {x : ℝ} (hx : B ≤ x) :
    ground m hm x = rightCoefficient m hm * exp (-x) := by
  have hμ := (feature_top_attained m hm).1.ne'
  have ht :
      m.eigenvalue 0 * ground m hm x =
        exp (-x) * ∫ y, exp y * (m.value y * ground m hm y) :=
    m.feature_eigenfunction_right (groundVector_eigen m hm) hB x hx
  unfold rightCoefficient
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hμ).mpr
  rw [mul_comm (ground m hm x), ht, mul_comm]

theorem compact_support_bounds (hc : HasCompactSupport m.value) :
    ∃ A B : ℝ, A ≤ B ∧ (∀ x < A, m.value x = 0) ∧ (∀ x > B, m.value x = 0) := by
  have hk : IsCompact (tsupport m.value) := hc
  obtain ⟨a, ha⟩ := hk.bddBelow
  obtain ⟨b, hb⟩ := hk.bddAbove
  refine ⟨min a b, b, min_le_right _ _, ?_, ?_⟩
  · intro x hx
    by_contra hn
    have hxs : x ∈ tsupport m.value := subset_tsupport _ hn
    exact (not_lt_of_ge (ha hxs)) (hx.trans_le (min_le_left _ _))
  · intro x hx
    by_contra hn
    have hxs : x ∈ tsupport m.value := subset_tsupport _ hn
    exact (not_lt_of_ge (hb hxs)) hx

theorem coefficients_pos (hc : HasCompactSupport m.value) :
    0 < leftCoefficient m hm ∧ 0 < rightCoefficient m hm := by
  obtain ⟨A, B, -, hA, hB⟩ := compact_support_bounds m hc
  have hl := ground_positive m hm A
  have hr := ground_positive m hm B
  rw [ground_left m hm hA le_rfl] at hl
  rw [ground_right m hm hB le_rfl] at hr
  exact ⟨pos_of_mul_pos_left hl (exp_pos _).le, pos_of_mul_pos_left hr (exp_pos _).le⟩

/-- The two normalizations from Lemma 3.1. -/
def uMinus (x : ℝ) : ℝ := ground m hm x / leftCoefficient m hm

def uPlus (x : ℝ) : ℝ := ground m hm x / rightCoefficient m hm

def proportionality : ℝ := rightCoefficient m hm / leftCoefficient m hm

theorem equation_div {m : PackingDensity} {u : ℝ → ℝ} (hu : SolvesGroundEquation m u) (c : ℝ) :
    SolvesGroundEquation m (fun x => u x / c) := by
  obtain ⟨d, hdu, hac, hde⟩ := hu.derivative
  refine ⟨⟨fun x => d x / c, fun x => (hdu x).div_const c, ?_, ?_⟩⟩
  · intro a b
    simpa only [div_eq_mul_inv, mul_comm] using (hac a b).const_mul c⁻¹
  · filter_upwards [hde] with x hx
    simpa only [mul_div_assoc] using hx.div_const c

theorem normalized_ground_solutions (hc : HasCompactSupport m.value) :
    SolvesGroundEquation m (uMinus m hm) ∧ SolvesGroundEquation m (uPlus m hm) ∧
    (∀ x, 0 < uMinus m hm x ∧ 0 < uPlus m hm x) ∧
    0 < proportionality m hm ∧ (∀ x, uMinus m hm x = proportionality m hm * uPlus m hm x) ∧
    (∀ x, (∀ z < x, m.value z = 0) → uMinus m hm x = exp x) ∧
    (∀ x, (∀ z > x, m.value z = 0) → uPlus m hm x = exp (-x)) := by
  obtain ⟨hl, hr⟩ := coefficients_pos m hm hc
  refine ⟨equation_div (ground_equation m hm) _, equation_div (ground_equation m hm) _,
    fun x => ⟨div_pos (ground_positive m hm x) hl, div_pos (ground_positive m hm x) hr⟩,
    div_pos hr hl, ?_, ?_, ?_⟩
  · intro x
    unfold uMinus uPlus proportionality
    field_simp [hl.ne',hr.ne']
  · intro x hx
    unfold uMinus
    rw [ground_left m hm hx le_rfl, mul_comm, mul_div_cancel_right₀ _ hl.ne']
  · intro x hx
    unfold uPlus
    rw [ground_right m hm hx le_rfl, mul_comm, mul_div_cancel_right₀ _ hr.ne']

end
end PersymmetricExtremals.Chains.GroundState
