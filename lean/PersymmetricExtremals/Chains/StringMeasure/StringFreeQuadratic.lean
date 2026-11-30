import PersymmetricExtremals.Chains.StringMeasure.StringGreenDomain
import PersymmetricExtremals.Chains.StringMeasure.StringGreenProbability
import PersymmetricExtremals.Chains.StringMeasure.StringEnergyFactor
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- Functions in the free-end energy domain of the concrete string. -/
structure StringFormDomain (f : ℝ → ℝ) : Prop where
  locallyAC : ∀ a b, AbsolutelyContinuousOnInterval f a b
  deriv_memLp : MemLp (deriv f) 2 volume
  mass_memLp : MemLp f 2 (stringMeasure m hm hc)
  freeEnds : ∀ a b, a ≤ b →
    (cdf (stringMeasure m hm hc) a = 0 ∧ cdf (stringMeasure m hm hc) b = 0) ∨
      (cdf (stringMeasure m hm hc) a = 1 ∧ cdf (stringMeasure m hm hc) b = 1) →
    f a = f b

def stringFormQuadratic (f : ℝ → ℝ) : ℝ :=
  (∫ x, (deriv f x)^2)+coupling m*varpi m hm*(∫ x, (f x)^2 ∂stringMeasure m hm hc)

private def stringFormVector {f : ℝ → ℝ} (hf : StringFormDomain m hm hc f) :
    WithLp 2 (Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (stringMeasure m hm hc)) :=
  WithLp.toLp 2
    (hf.deriv_memLp.toLp (deriv f), Real.sqrt (coupling m*varpi m hm) • hf.mass_memLp.toLp f)

private theorem inner_toLp_real {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ x, f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
  rw [hfx,hgx,Real.inner_apply,mul_comm]

theorem stringFreeForm_split {f g : ℝ → ℝ}
    (hf : StringFormDomain m hm hc f) (hg : StringFormDomain m hm hc g) :
    stringFreeForm m hm hc f g = (∫ x, deriv f x*deriv g x)+
      coupling m*varpi m hm*(∫ x, f x*g x ∂stringMeasure m hm hc) := by
  let ρ := stringDensity m hm hc
  let c := coupling m*varpi m hm
  let μ := stringMeasure m hm hc
  let P (x : ℝ) := f x*g x
  have hD : Integrable (fun x => deriv f x*deriv g x) :=
    hf.deriv_memLp.integrable_mul hg.deriv_memLp
  have hM : Integrable P μ := hf.mass_memLp.integrable_mul hg.mass_memLp
  have hρ : Measurable (fun x => ENNReal.ofReal (ρ x)) :=
    (stringDensity_measurable m hm hc).ennreal_ofReal
  have hρfin : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change Integrable P (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) at hM
  have hρM := (integrable_withDensity_iff_integrable_smul' hρ hρfin).1 hM
  have hfactor : (fun x => c*ρ x*f x*g x) =
      fun x => c*((ENNReal.ofReal (ρ x)).toReal • P x) := by
    funext x
    rw [ENNReal.toReal_ofReal (stringDensity_nonneg m hm hc x),smul_eq_mul]
    unfold P
    ring
  unfold stringFreeForm
  change (∫ x, deriv f x*deriv g x+c*ρ x*f x*g x) = (∫ x, deriv f x*deriv g x)+c*(∫ x, P x ∂μ)
  rw [integral_add hD (by rw [hfactor]; exact hρM.const_mul c)]
  rw [hfactor,integral_const_mul]
  change _ = _+c*(∫ x, P x ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
  rw [integral_withDensity_eq_integral_toReal_smul hρ hρfin]

theorem stringFreeForm_self {f : ℝ → ℝ} (hf : StringFormDomain m hm hc f) :
    stringFreeForm m hm hc f f = stringFormQuadratic m hm hc f := by
  rw [stringFreeForm_split m hm hc hf hf]
  simp only [stringFormQuadratic,pow_two]

private theorem inner_stringFormVector {f g : ℝ → ℝ}
    (hf : StringFormDomain m hm hc f) (hg : StringFormDomain m hm hc g) :
    ⟪stringFormVector m hm hc hf,stringFormVector m hm hc hg⟫_ℝ =
      stringFreeForm m hm hc f g := by
  let c := coupling m*varpi m hm
  have hc₀ : 0 ≤ c := (stringEnergy_positive_scale m hm hc).1.le
  rw [WithLp.prod_inner_apply]
  change ⟪hf.deriv_memLp.toLp (deriv f),hg.deriv_memLp.toLp (deriv g)⟫_ℝ+
    ⟪Real.sqrt c • hf.mass_memLp.toLp f,Real.sqrt c • hg.mass_memLp.toLp g⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,inner_toLp_real,inner_toLp_real,
    ← mul_assoc,← pow_two,Real.sq_sqrt hc₀,stringFreeForm_split m hm hc hf hg]

theorem stringFormQuadratic_nonneg {f : ℝ → ℝ} (hf : StringFormDomain m hm hc f) :
    0 ≤ stringFormQuadratic m hm hc f := by
  rw [← stringFreeForm_self m hm hc hf,← inner_stringFormVector m hm hc hf hf,
    real_inner_self_eq_norm_sq]
  positivity

theorem stringFreeForm_cauchy {f g : ℝ → ℝ}
    (hf : StringFormDomain m hm hc f) (hg : StringFormDomain m hm hc g) :
    (stringFreeForm m hm hc f g)^2 ≤ stringFormQuadratic m hm hc f*stringFormQuadratic m hm hc g := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (stringFormVector m hm hc hf) (stringFormVector m hm hc hg)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← stringFreeForm_self m hm hc hf,← stringFreeForm_self m hm hc hg]
  simpa only [Real.norm_eq_abs,sq_abs,mul_pow,← real_inner_self_eq_norm_sq,inner_stringFormVector] using h'

theorem stringFormDomain_add_const {f : ℝ → ℝ} (hf : StringFormDomain m hm hc f) (a : ℝ) :
    StringFormDomain m hm hc (fun x => f x+a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    have hcst : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) u v :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => a)).contDiffOn.absolutelyContinuousOnInterval
    exact (hf.locallyAC u v).fun_add hcst
  · have he : (deriv fun x => f x+a) = deriv f := funext fun _ => deriv_add_const a
    rw [he]
    exact hf.deriv_memLp
  · exact hf.mass_memLp.add (memLp_const a)
  · intro x y hxy hEnd
    rw [hf.freeEnds x y hxy hEnd]

theorem stringExpGreen_domain {z : ℝ}
    (hz : z ∈ closure {t | cdf (stringMeasure m hm hc) t ∈ Ioo (0:ℝ) 1}) :
    StringFormDomain m hm hc (fun y => stringExpGreen m hm hc y z) := by
  let c := coupling m*varpi m hm
  have hc' : 0 < c := (stringEnergy_positive_scale m hm hc).1
  let G (y : ℝ) := stringExpGreen m hm hc y z
  refine ⟨stringExpGreen_locallyAC m hm hc z,stringExpGreen_deriv_memLp m hm hc z,?_,
    fun _ _ hab hEnd => stringExpGreen_constant_end_hull m hm hc hz hab hEnd⟩
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    (stringCenteredGreen_bound m hm hc z)
  refine MemLp.of_bound (stringExpGreen_continuous m hm hc z).aestronglyMeasurable ((M+1)/c)
    (ae_of_all _ fun y => ?_)
  have hB : |c*G y-1| ≤ M := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,stringCenteredGreen,c,G] using
      hM (mem_range_self y)
  rw [Real.norm_eq_abs]
  apply (le_div_iff₀ hc').2
  calc
    |G y| * c = |c*G y| := by rw [abs_mul,abs_of_pos hc',mul_comm]
    _ = |(c*G y-1)+1| := by rw [sub_add_cancel]
    _ ≤ |c*G y-1|+|1| := abs_add_le _ _
    _ ≤ M+1 := by rw [abs_one]; exact add_le_add_left hB _

end
end PersymmetricExtremals.Chains.StringMeasure
