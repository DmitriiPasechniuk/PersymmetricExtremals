import PersymmetricExtremals.Chains.StringMeasure.StringFreeQuadratic

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The larger class includes constants. The centered class has zero string
mass and retains the same two free ends. -/
def StringMeanZeroDomain (f : ℝ → ℝ) : Prop :=
  StringFormDomain m hm hc f ∧ (∫ x, f x ∂stringMeasure m hm hc) = 0

def stringEvaluationQuotient (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  (f z)^2/stringFormQuadratic m hm hc f

private theorem stringEvaluationQuotient_greatest (z : ℝ) (P : (ℝ → ℝ) → Prop)
    {G : ℝ → ℝ} (hG : P G) (hDomain : ∀ f, P f → StringFormDomain m hm hc f)
    (hRepro : ∀ f, P f → stringFreeForm m hm hc f G = f z) :
    IsGreatest ((stringEvaluationQuotient m hm hc z) '' Set.ofPred P) (G z) := by
  let Q := stringFormQuadratic m hm hc
  have hQ : Q G = G z :=
    (stringFreeForm_self m hm hc (hDomain G hG)).symm.trans (hRepro G hG)
  have hGN : 0 ≤ G z := by
    rw [← hQ]
    exact stringFormQuadratic_nonneg m hm hc (hDomain G hG)
  constructor
  · refine ⟨G,hG,?_⟩
    change (G z)^2/Q G = G z
    rw [hQ,pow_two]
    by_cases h : G z = 0
    · simp [h]
    · exact mul_div_cancel_right₀ (G z) h
  · rintro r ⟨f,hf,rfl⟩
    have hfn : 0 ≤ Q f := stringFormQuadratic_nonneg m hm hc (hDomain f hf)
    change (f z)^2/Q f ≤ G z
    rcases hfn.eq_or_lt with h | h
    · rw [← h,div_zero]
      exact hGN
    · apply (div_le_iff₀ h).2
      have hb := stringFreeForm_cauchy m hm hc (hDomain f hf) (hDomain G hG)
      rw [hRepro f hf] at hb
      change (f z)^2 ≤ Q f*Q G at hb
      rw [hQ,mul_comm (Q f)] at hb
      exact hb

theorem stringExpGreen_mass_integral (z : ℝ)
    (hz : z ∈ closure {t | cdf (stringMeasure m hm hc) t ∈ Ioo (0:ℝ) 1}) :
    (∫ x, stringExpGreen m hm hc x z ∂stringMeasure m hm hc) =
      (coupling m*varpi m hm)⁻¹ := by
  let μ := stringMeasure m hm hc
  let c := coupling m*varpi m hm
  let G (x : ℝ) := stringExpGreen m hm hc x z
  have hc₀ : c ≠ 0 := (stringEnergy_positive_scale m hm hc).1.ne'
  have hI : Integrable G μ := (stringExpGreen_domain m hm hc hz).mass_memLp.integrable (by norm_num)
  have h := stringCenteredGreen_zero_mean m hm hc z
  change (∫ x, c*G x-1 ∂μ) = 0 at h
  rw [integral_sub (hI.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  change (∫ x, G x ∂μ) = c⁻¹
  rw [← one_div]
  apply (eq_div_iff hc₀).2
  linarith only [h,show (∫ x, G x ∂μ)*c = c*(∫ x, G x ∂μ) from mul_comm _ _]

theorem stringFormQuadratic_add_const {g : ℝ → ℝ}
    (hg : StringMeanZeroDomain m hm hc g) (a : ℝ) :
    stringFormQuadratic m hm hc (fun x => a+g x) =
      (coupling m*varpi m hm)*a^2+stringFormQuadratic m hm hc g := by
  let μ := stringMeasure m hm hc
  have hgi : Integrable g μ := hg.1.mass_memLp.integrable (by norm_num)
  have hg2 : Integrable (fun x => (g x)^2) μ := by
    simp only [pow_two]
    change Integrable (g*g) μ
    exact hg.1.mass_memLp.integrable_mul hg.1.mass_memLp
  have h₁ : (fun x => (a+g x)^2) = fun x => (a^2+2*a*g x)+(g x)^2 := by
    funext x
    ring
  have h₂ : (∫ x, (a+g x)^2 ∂μ) = a^2+∫ x, (g x)^2 ∂μ := by
    have hC : Integrable (fun _ : ℝ => a^2) μ := integrable_const _
    have hL : Integrable (fun x => 2*a*g x) μ := hgi.const_mul (2*a)
    have hS : Integrable (fun x => a^2+2*a*g x) μ := hC.add hL
    rw [h₁,integral_add hS hg2,integral_add hC hL,integral_const_mul,
      integral_const,probReal_univ,one_smul]
    have hm₀ : (∫ x, g x ∂μ) = 0 := hg.2
    rw [hm₀,mul_zero,add_zero]
  unfold stringFormQuadratic
  rw [deriv_const_add',h₂]
  ring

theorem stringGreen_rayleigh (z : ℝ)
    (hz : z ∈ closure {t | cdf (stringMeasure m hm hc) t ∈ Ioo (0:ℝ) 1}) :
    IsGreatest ((stringEvaluationQuotient m hm hc z) '' {f | StringFormDomain m hm hc f})
      (stringExpGreen m hm hc z z) ∧
    IsGreatest ((stringEvaluationQuotient m hm hc z) '' {f | StringMeanZeroDomain m hm hc f})
      (stringExpGreen m hm hc z z-(coupling m*varpi m hm)⁻¹) := by
  let c := coupling m*varpi m hm
  let μ := stringMeasure m hm hc
  let G (x : ℝ) := stringExpGreen m hm hc x z
  let H (x : ℝ) := G x-c⁻¹
  have hG := stringExpGreen_domain m hm hc hz
  have hH : StringFormDomain m hm hc H := by
    simpa only [H,sub_eq_add_neg] using stringFormDomain_add_const m hm hc hG (-c⁻¹)
  have hIG : Integrable G μ := hG.mass_memLp.integrable (by norm_num)
  have hMG : (∫ x, G x ∂μ) = c⁻¹ := stringExpGreen_mass_integral m hm hc z hz
  have hHM : StringMeanZeroDomain m hm hc H := by
    refine ⟨hH,?_⟩
    change (∫ x, G x-c⁻¹ ∂μ) = 0
    rw [integral_sub hIG (integrable_const _),hMG,integral_const,probReal_univ,one_smul,sub_self]
  have hRepro (f : ℝ → ℝ) (hf : StringFormDomain m hm hc f) :
      stringFreeForm m hm hc f G = f z :=
    stringExpGreen_reproduces m hm hc z hf.locallyAC
  have hReproZero (f : ℝ → ℝ) (hf : StringMeanZeroDomain m hm hc f) :
      stringFreeForm m hm hc f H = f z := by
    have hEq := hRepro f hf.1
    rw [stringFreeForm_split m hm hc hf.1 hG] at hEq
    rw [stringFreeForm_split m hm hc hf.1 hH]
    have hIf : Integrable f μ := hf.1.mass_memLp.integrable (by norm_num)
    have hProd : Integrable (fun x => f x*G x) μ :=
      hf.1.mass_memLp.integrable_mul hG.mass_memLp
    have hDiff : (fun x => f x*H x) = fun x => f x*G x-c⁻¹*f x := by
      funext x
      unfold H
      ring
    change (∫ x, deriv f x*deriv (fun y => G y-c⁻¹) x)+c*(∫ x, f x*H x ∂μ) = f z
    rw [deriv_sub_const_fun,hDiff,integral_sub hProd (hIf.const_mul _),integral_const_mul]
    have hfi : (∫ x, f x ∂μ) = 0 := hf.2
    rw [hfi,mul_zero,sub_zero]
    exact hEq
  exact ⟨
    stringEvaluationQuotient_greatest m hm hc z _ (G := G) hG (fun _ hf => hf) hRepro,
    stringEvaluationQuotient_greatest m hm hc z _ (G := H) hHM (fun _ hf => hf.1) hReproZero⟩

theorem stringGreen_supremum (p : UnitPoint) :
    let c := coupling m*varpi m hm
    let z := stringQuantile m hm hc p
    let Q := stringEvaluationQuotient m hm hc z
    let all := Q '' {f | StringFormDomain m hm hc f}
    let centered := Q '' {f | StringMeanZeroDomain m hm hc f}
    stringExpGreen m hm hc z z = sSup all ∧
    c*stringExpGreen m hm hc z z = 1+c*sSup centered := by
  intro c z Q all centered
  let μ := stringMeasure m hm hc
  have hz : z ∈ closure {t | cdf μ t ∈ Ioo (0:ℝ) 1} :=
    subset_closure (show cdf μ z ∈ Ioo (0:ℝ) 1 by
      change cdf μ (quantile μ p) ∈ Ioo (0:ℝ) 1
      rw [cdf_quantile p.property]
      exact p.property)
  obtain ⟨hA,hB⟩ := stringGreen_rayleigh m hm hc z hz
  refine ⟨hA.csSup_eq.symm,?_⟩
  change IsGreatest centered (stringExpGreen m hm hc z z-c⁻¹) at hB
  rw [hB.csSup_eq]
  have hc₀ : c ≠ 0 := (stringEnergy_positive_scale m hm hc).1.ne'
  rw [mul_sub,mul_inv_cancel₀ hc₀]
  ring

end
end PersymmetricExtremals.Chains.StringMeasure
