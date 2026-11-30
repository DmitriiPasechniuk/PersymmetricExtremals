import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import PersymmetricExtremals.Chains.SineContinuum.LegendreOrthogonality
import PersymmetricExtremals.Chains.SineContinuum.LegendrePolynomialBasis

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter MeasureTheory Polynomial Real Set
open scoped Topology
noncomputable section

private abbrev μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

private theorem integrable_mul_test {h g : ℝ → ℝ} (hh : Integrable h μ) (hg : Continuous g) :
    Integrable (fun s => g s*h s) μ := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) hg.continuousOn
  apply (hh.norm.const_mul B).mono' (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB s (Ioo_subset_Icc_self hs)) (norm_nonneg _)

private theorem polynomial_annihilation {h : ℝ → ℝ} (hh : Integrable h μ)
    (hL : ∀ k : ℕ, (∫ s, legendreValue k s*h s ∂μ)=0) (p : ℝ[X]) :
    (∫ s, p.eval s*h s ∂μ)=0 := by
  have hp : p∈Submodule.span ℝ (range shifted) := by rw [shifted_span]; trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k,rfl⟩ := hq
    exact hL k
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [eval_add,add_mul]
    rw [integral_add (integrable_mul_test hh p.continuous) (integrable_mul_test hh q.continuous),
      hp,hq,add_zero]
  | smul c p _ hp =>
    simp only [eval_smul,smul_eq_mul,mul_assoc,integral_const_mul,hp,mul_zero]

private theorem continuous_annihilation {h : ℝ → ℝ} (hh : Integrable h μ)
    (hP : ∀ p : ℝ[X], (∫ s, p.eval s*h s ∂μ)=0) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s, g s*h s ∂μ)=0 := by
  let T := ∫ s, g s*h s ∂μ
  let M := ∫ s, ‖h s‖ ∂μ
  have hM : 0≤M := integral_nonneg fun _ => norm_nonneg _
  change T=0
  by_contra ht
  have hT : 0<‖T‖ := norm_pos_iff.mpr ht
  let ε := ‖T‖/(2*(1+M))
  have hε : 0<ε := by unfold ε; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn ε hε
  have hDiff : (∫ s, (g s-p.eval s)*h s ∂μ)=T := by
    simp only [sub_mul]
    rw [integral_sub (integrable_mul_test hh hg) (integrable_mul_test hh p.continuous),hP p,sub_zero]
  have hBound : ‖T‖≤ε*M := calc
    _ ≤ ∫ s, ‖(g s-p.eval s)*h s‖ ∂μ := by
      rw [← hDiff]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ s, ε*‖h s‖ ∂μ := by
      apply integral_mono_ae (integrable_mul_test hh (hg.sub p.continuous)).norm (hh.norm.const_mul ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_mul,Real.norm_eq_abs,Pi.sub_apply,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hp s (Ioo_subset_Icc_self hs)).le (norm_nonneg _)
    _ = _ := integral_const_mul _ _
  have hεT : ‖T‖=ε*(2*(1+M)) := by
    have hd : 0<2*(1+M) := by positivity
    unfold ε
    field_simp [hd.ne']
  nlinarith only [hεT,hBound,hε,mul_nonneg hε.le hM]

/-- An integrable density on the unit interval with all shifted Legendre moments zero vanishes
almost everywhere. Uniform approximation is applied to continuous tests against the density. -/
theorem shiftedLegendre_ae_eq_zero_of_orthogonal {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo (0:ℝ) 1))
    (hL : ∀ k : ℕ, (∫ s in Ioo (0:ℝ) 1, legendreValue k s*h s)=0) :
    h =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0 := by
  change h =ᵐ[μ] 0
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hh
  intro E hE
  let δ (n : ℕ) : ℝ := 1/(n+1)
  have hδ (n : ℕ) : 0<δ n := by unfold δ; positivity
  let g (n : ℕ) (x : ℝ) : ℝ := thickenedIndicator (hδ n) E x
  have hg (n : ℕ) : Continuous (g n) :=
    NNReal.continuous_coe.comp (thickenedIndicator (hδ n) E).continuous
  have hI (n : ℕ) : (∫ s, g n s*h s ∂μ)=0 :=
    continuous_annihilation hh (polynomial_annihilation hh hL) (hg n)
  have hlim : Tendsto (fun n => ∫ s, g n s*h s ∂μ) atTop (𝓝 (∫ s in E,h s ∂μ)) := by
    rw [← integral_indicator hE.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun s => ‖h s‖)
    · intro n
      exact (hg n).aestronglyMeasurable.mul hh.aestronglyMeasurable
    · exact hh.norm
    · intro n
      filter_upwards with s
      rw [norm_mul,Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact_mod_cast thickenedIndicator_le_one (hδ n) E s
    · have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hTendsto := thickenedIndicator_tendsto_indicator_closure hδ hδ₀ E
      rw [hE.closure_eq,tendsto_pi_nhds] at hTendsto
      filter_upwards with s
      have hs := (NNReal.continuous_coe.continuousAt.tendsto.comp (hTendsto s)).mul
        (tendsto_const_nhds (x:=h s))
      by_cases hm : s∈E
      · simpa [g,indicator_of_mem hm] using hs
      · simpa [g,indicator_of_notMem hm] using hs
  have he : (0:ℝ) = ∫ s in E,h s ∂μ := by
    simpa only [hI,tendsto_const_nhds_iff] using hlim
  exact he.symm

end
end PersymmetricExtremals.Chains.SineContinuum
