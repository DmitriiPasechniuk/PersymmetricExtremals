import PersymmetricExtremals.Chains.Continuum.DensitySimplicity
import PersymmetricExtremals.Chains.GroundState.SpectralTop

namespace PersymmetricExtremals.Chains.GroundState

open MeasureTheory Real Set Continuum Sobolev
open scoped InnerProductSpace
noncomputable section

variable (m : PackingDensity)

/-- The spectral parameter in the ground-state differential equation. -/
def coupling : ℝ := 2 / m.eigenvalue 0

/-- The absolute value representative of a weighted square-integrable function. -/
def absoluteLp {μ : Measure ℝ} (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (Lp.memLp f).norm.toLp fun x => ‖f x‖

theorem absoluteLp_ae {μ : Measure ℝ} (f : Lp ℝ 2 μ) :
    absoluteLp f =ᵐ[μ] fun x => |f x| := by
  have h : absoluteLp f =ᵐ[μ] (fun x => ‖f x‖) := (Lp.memLp f).norm.coeFn_toLp
  simpa only [Real.norm_eq_abs] using h

theorem absoluteLp_norm {μ : Measure ℝ} (f : Lp ℝ 2 μ) :
    ‖absoluteLp f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [absoluteLp_ae f] with x hx
  change absoluteLp f x * absoluteLp f x = f x * f x
  rw [hx, ← pow_two, sq_abs, pow_two]

theorem kernel_absolute_domination (f : m.space) :
    ∀ᵐ x ∂m.measure, |m.kernel f x| ≤ m.kernel (absoluteLp f) x := by
  filter_upwards [m.kernel_ae f, m.kernel_ae (absoluteLp f)] with x hx hy
  rw [hx, hy]
  have h := norm_integral_le_integral_norm
    (μ := m.measure) (f := fun y => exp (-|x-y|) * f y)
  simp only [Real.norm_eq_abs] at h
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [absoluteLp_ae f] with y hy'
  rw [hy', abs_mul, abs_of_pos (exp_pos _)]

theorem kernel_absolute_quadratic (f : m.space) :
    inner ℝ f (m.kernel f) ≤ inner ℝ (absoluteLp f) (m.kernel (absoluteLp f)) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) f (m.kernel f))
    (L2.integrable_inner (𝕜 := ℝ) (absoluteLp f) (m.kernel (absoluteLp f)))
  filter_upwards [absoluteLp_ae f, kernel_absolute_domination m f] with x hx hb
  change m.kernel f x * f x ≤ m.kernel (absoluteLp f) x * absoluteLp f x
  rw [hx]
  calc
    _ ≤ |m.kernel f x * f x| := le_abs_self _
    _ = |m.kernel f x| * |f x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem kernel_positive : m.kernel.IsPositive := by
  simpa only [ContinuousLinearMap.adjoint_adjoint, PackingDensity.kernel] using
    ContinuousLinearMap.isPositive_adjoint_comp_self m.evaluation.adjoint

theorem kernel_quadratic_bound (f : m.space) :
    inner ℝ f (m.kernel f) ≤ m.eigenvalue 0 * ‖f‖^2 := by
  let μ := m.eigenvalue 0
  let A := m.evaluation
  have hμ : 0 ≤ μ := m.featureSpectralData.eigenvalue_nonneg 0
  have hb (u : FeatureSpace) : ‖A u‖ ≤ sqrt μ * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, sq_sqrt hμ, ← real_inner_self_eq_norm_sq, ← A.adjoint_inner_right]
    change inner ℝ u ((m.evaluation.adjoint ∘L m.evaluation) u) ≤ _
    rw [m.evaluation_gram]
    exact m.featureSpectralData.top_quadratic_bound u
  have hA : ‖A‖ ≤ sqrt μ := A.opNorm_le_bound (sqrt_nonneg _) hb
  have hf : ‖A.adjoint f‖ ≤ sqrt μ * ‖f‖ := by
    have h := A.adjoint.le_opNorm f
    rw [LinearIsometryEquiv.norm_map] at h
    exact h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  change inner ℝ f (A (A.adjoint f)) ≤ μ * ‖f‖^2
  rw [← A.adjoint_inner_left, real_inner_self_eq_norm_sq, ← sq_sqrt hμ, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hf

theorem feature_top_attained (hm : 0 < ∫ x, m.value x) :
    0 < m.eigenvalue 0 ∧ ∃ u : FeatureSpace, ‖u‖ = 1 ∧ m.featureGram u = m.eigenvalue 0 • u := by
  let D := m.featureSpectralData
  have htrace : (∑' i, D.eig i) = ∫ x, m.value x := by
    have h := densityOperator_trace D.basis m.integrable
    change (∑' i, inner ℝ (D.basis i) (m.featureGram (D.basis i))) = ∫ x, m.value x at h
    simpa only [D.diagonal_eq] using h
  exact D.top_attained (htrace ▸ hm)

private theorem kernel_eigen_of_equality (f : m.space)
    (he : inner ℝ f (m.kernel f) = m.eigenvalue 0 * ‖f‖^2) :
    m.kernel f = m.eigenvalue 0 • f := by
  by_cases hf : f = 0
  · simp [hf]
  have hmax : IsMaxOn m.kernel.reApplyInnerSelf (Metric.sphere (0 : m.space) ‖f‖) f := by
    apply isMaxOn_iff.mpr
    intro g hg
    have hn : ‖g‖ = ‖f‖ := by simpa only [Metric.mem_sphere, dist_zero_right] using hg
    have hb := kernel_quadratic_bound m g
    rw [hn, ← he] at hb
    simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      real_inner_comm] using hb
  have heig := (kernel_positive m).isSelfAdjoint.eq_smul_self_of_isLocalExtrOn_real
    (Or.inr hmax.isLocalMaxOn)
  rw [ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, real_inner_comm] at heig
  change m.kernel f = (inner ℝ f (m.kernel f) / ‖f‖^2) • f at heig
  rw [he, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf))] at heig
  exact heig

/-- Absolute value preserves the maximizing eigenspace of the concrete weighted kernel. -/
theorem kernel_absolute_eigen {f : m.space} (hf : m.kernel f = m.eigenvalue 0 • f) :
    m.kernel (absoluteLp f) = m.eigenvalue 0 • absoluteLp f := by
  apply kernel_eigen_of_equality m
  have hq : inner ℝ f (m.kernel f) = m.eigenvalue 0 * ‖f‖^2 := by
    rw [hf, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := kernel_absolute_quadratic m f
  rw [hq, ← absoluteLp_norm f] at h
  exact le_antisymm (kernel_quadratic_bound m _) h

theorem exists_nonnegative_kernel_eigenfunction (hm : 0 < ∫ x, m.value x) :
    ∃ g : m.space, g ≠ 0 ∧ (∀ᵐ x ∂m.measure, 0 ≤ g x) ∧
      m.kernel g = m.eigenvalue 0 • g := by
  obtain ⟨hμ, u, hu, he⟩ := feature_top_attained m hm
  let f := m.evaluation u
  have hf : f ≠ 0 := by
    intro hz
    have hz' : m.featureGram u = 0 := by
      rw [← m.evaluation_gram]
      exact (show m.evaluation.adjoint f = 0 by rw [hz, map_zero])
    have hu' := (smul_eq_zero.mp (he.symm.trans hz')).resolve_left hμ.ne'
    rw [hu', norm_zero] at hu
    norm_num at hu
  have he' : m.kernel f = m.eigenvalue 0 • f := by
    change m.evaluation ((m.evaluation.adjoint ∘L m.evaluation) u) = _
    rw [m.evaluation_gram, he, map_smul]
  refine ⟨absoluteLp f, ?_, ?_, kernel_absolute_eigen m he'⟩
  · rw [← norm_ne_zero_iff, absoluteLp_norm, norm_ne_zero_iff]
    exact hf
  · filter_upwards [absoluteLp_ae f] with x hx
    rw [hx]
    exact abs_nonneg _

private theorem kernel_convolution_pos_of_nonnegative (g : m.space) (hg : g ≠ 0)
    (hgn : ∀ᵐ y ∂m.measure, 0 ≤ g y) (x : ℝ) :
    0 < ∫ y, exp (-|x-y|) * g y ∂m.measure := by
  have hInt : Integrable (fun y => exp (-|x-y|) * g y) m.measure := by
    have hi : Integrable g m.measure := (Lp.memLp g).integrable (by norm_num)
    have hc : Continuous (fun y : ℝ => exp (-|x-y|)) := by fun_prop
    exact hi.bdd_mul (c := 1) hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have hnonneg : ∀ᵐ y ∂m.measure, 0 ≤ exp (-|x-y|) * g y :=
    hgn.mono fun y hy => mul_nonneg (exp_pos _).le hy
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun hz => hg ?_
  have ha := (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp hz.symm
  apply Lp.ext
  filter_upwards [ha, Lp.coeFn_zero ℝ 2 m.measure] with y hy hz'
  rw [hz']
  exact (mul_eq_zero.mp hy).resolve_left (exp_ne_zero _)

/-- The strictly positive kernel sends every nonzero absolute-value vector to a
strictly positive function at each point. -/
theorem kernel_absolute_convolution_pos {f : m.space} (hf : f ≠ 0) (x : ℝ) :
    0 < ∫ y, exp (-|x-y|) * |f y| ∂m.measure := by
  have hf' : absoluteLp f ≠ 0 := by
    rw [← norm_ne_zero_iff, absoluteLp_norm, norm_ne_zero_iff]
    exact hf
  have hn : ∀ᵐ y ∂m.measure, 0 ≤ absoluteLp f y := by
    filter_upwards [absoluteLp_ae f] with y hy
    rw [hy]
    exact abs_nonneg _
  calc
    0 < ∫ y, exp (-|x-y|) * absoluteLp f y ∂m.measure :=
      kernel_convolution_pos_of_nonnegative m _ hf' hn x
    _ = ∫ y, exp (-|x-y|) * |f y| ∂m.measure :=
      integral_congr_ae ((absoluteLp_ae f).mono fun y hy =>
        congrArg (fun t => exp (-|x-y|) * t) hy)

theorem ground_eigenfunction_exists (hm : 0 < ∫ x, m.value x) :
    ∃ g : m.space, g ≠ 0 ∧ m.kernel g = m.eigenvalue 0 • g ∧
      (∀ x, 0 < packingRep (m.evaluation.adjoint g) x) ∧
      m.featureGram (m.evaluation.adjoint g) = m.eigenvalue 0 • m.evaluation.adjoint g := by
  obtain ⟨g, hg, hgn, he⟩ := exists_nonnegative_kernel_eigenfunction m hm
  refine ⟨g, hg, he, ?_, ?_⟩
  · intro x
    rw [m.evaluation_adjoint_rep g x]
    exact kernel_convolution_pos_of_nonnegative m g hg hgn x
  · rw [← m.evaluation_gram]
    change m.evaluation.adjoint (m.kernel g) = _
    rw [he, map_smul]

end
end PersymmetricExtremals.Chains.GroundState
