import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import PersymmetricExtremals.Chains.SineContinuum.CuspComplexThetaLimits

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set ModularForm SlashInvariantForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Modular Topology

noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
def cuspLevelOneFromST (f : ℂ → ℂ) (k : ℤ)
    (hhol : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hs : ∀ z : ℂ, 0 < z.im → f (-1/z) = z^k * f z)
    (ht : ∀ z : ℂ, 0 < z.im → f (z+1) = f z)
    {L : ℂ} (hlim : Tendsto (fun z : ℍ => f z) atImInfty (𝓝 L)) : ModularForm 𝒮ℒ k := by
  let F (z : ℍ) := f z
  have hS : (F ∣[k] ModularGroup.S) = F := by
    ext z
    rw [slash_S_apply]
    change f ((-(z:ℂ))⁻¹) * (z:ℂ)^(-k) = f z
    rw [inv_neg, ← one_div, ← neg_div, hs _ z.2, zpow_neg]
    field_simp [zpow_ne_zero _ z.ne_zero]
  have hT : (F ∣[k] ModularGroup.T) = F := by
    ext z
    rw [SL_slash_apply, denom, modular_T_smul, ModularGroup.T]
    simpa [F, add_comm] using ht (z:ℂ) z.2
  have hinv := slash_action_generators_SL2Z hS hT
  refine {
    toFun := F
    slash_action_eq' := ?_
    holo' := ?_
    bdd_at_cusps' := ?_
  }
  · rintro _ ⟨γ, rfl⟩
    exact hinv γ
  · rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (fun z hz => (hhol z hz).differentiableWithinAt) fun z hz => ?_
    simp [F, ofComplex_apply_of_im_pos hz]
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [hinv γ]
    rw [isBoundedAtImInfty_iff]
    have hlim₁ : ∀ᶠ z in atImInfty, ‖F z‖ < ‖L‖+1 :=
      (tendsto_norm.comp hlim).eventually_lt_const (lt_add_one _)
    obtain ⟨A,hA⟩ := (atImInfty_mem _).mp hlim₁
    exact ⟨‖L‖+1, A, fun z hz => (hA z hz).le⟩

private theorem cuspLevelOne_eq_of_limit {k : ℕ} (hk : k < 12)
    {f g : ModularForm 𝒮ℒ (k:ℤ)} {L : ℂ}
    (hf : Tendsto (fun z : ℍ => f z) atImInfty (𝓝 L))
    (hg : Tendsto (fun z : ℍ => g z) atImInfty (𝓝 L)) : f = g := by
  have hlim : Tendsto (fun z : ℍ => (f-g) z) atImInfty (𝓝 0) := by
    simpa only [sub_apply, sub_self] using hf.sub hg
  have hc : (qExpansion 1 (f-g)).coeff 0 = 0 := by
    change (qExpansion 1 (⇑(f-g))).coeff 0 = 0
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero (f-g) one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex (f-g) one_mem_strictPeriods_SL)]
    exact hlim.limUnder_eq
  have ho : (1 : ℕ∞) ≤ (qExpansion 1 (f-g)).order :=
    PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
      (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have hz : k/12 = 0 := Nat.div_eq_of_lt hk
  have h0 : f-g = 0 := sturm_bound_levelOne_nat (by rw [hz]; exact zero_lt_one.trans_le ho)
  exact sub_eq_zero.mp h0

/-- The cubic expression in the fourth powers of the three theta constants. -/
def cuspThetaEisenstein (z : ℂ) : ℂ :=
  let A := cuspComplexThetaTwo z ^ 4
  let B := cuspComplexThetaFour z ^ 4
  let C := cuspComplexThetaThree z ^ 4
  (A+C)*(C+B)*(B-A)/2

theorem cuspThetaEisenstein_holo {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ cuspThetaEisenstein z := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_differentiableAt hz
  unfold cuspThetaEisenstein
  fun_prop

private theorem cuspThetaJ_four (z : ℂ) :
    (((-I*z) ^ (1/2:ℂ)) : ℂ)^4 = -z^2 := by
  rw [← cpow_nat_mul, show ((4:ℕ):ℂ)*(1/2) = 2 by norm_num, cpow_ofNat,
    mul_pow, neg_sq, I_sq, neg_one_mul]

private theorem cuspThetaEisenstein_S {z : ℂ} (hz : 0 < z.im) :
    cuspThetaEisenstein (-1/z) = z^(6:ℤ)*cuspThetaEisenstein z := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_invert hz
  let J := (-I*z)^(1/2:ℂ)
  have hJ : J^4 = -z^2 := cuspThetaJ_four z
  change cuspComplexThetaTwo (-1/z) = J*cuspComplexThetaFour z at h₂
  change cuspComplexThetaThree (-1/z) = J*cuspComplexThetaThree z at h₃
  change cuspComplexThetaFour (-1/z) = J*cuspComplexThetaTwo z at h₄
  unfold cuspThetaEisenstein
  rw [h₂,h₃,h₄]
  simp only [mul_pow, hJ, zpow_ofNat]
  ring

private theorem cuspThetaEisenstein_T (z : ℂ) :
    cuspThetaEisenstein (z+1) = cuspThetaEisenstein z := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_translate z
  have hp : Complex.exp (π*I/4)^4 = -1 := by
    rw [← Complex.exp_nat_mul,
      show ((4:ℕ):ℂ)*((π:ℂ)*I/4) = π*I by push_cast; ring,
      exp_pi_mul_I]
  unfold cuspThetaEisenstein
  rw [h₂,h₃,h₄,mul_pow,hp]
  ring

private theorem cuspThetaEisenstein_limit :
    Tendsto (fun z : ℍ => cuspThetaEisenstein z) atImInfty (𝓝 1) := by
  have h₂ := cuspComplexTheta_limit_two.pow 4
  have h₃ := cuspComplexTheta_limit_three.pow 4
  have h₄ := cuspComplexTheta_limit_four.pow 4
  have h := (((h₂.add h₃).mul (h₃.add h₄)).mul (h₄.sub h₂)).div_const (2:ℂ)
  norm_num at h
  exact h

private def cuspThetaEisensteinForm : ModularForm 𝒮ℒ 6 :=
  cuspLevelOneFromST cuspThetaEisenstein 6 (fun _ => cuspThetaEisenstein_holo)
    (fun _ => cuspThetaEisenstein_S) (fun z _ => cuspThetaEisenstein_T z) cuspThetaEisenstein_limit

theorem cuspThetaEisenstein_eq_E6 (z : ℍ) :
    cuspThetaEisenstein z = ModularForm.E₆ z := by
  have h : cuspThetaEisensteinForm = ModularForm.E₆ :=
    cuspLevelOne_eq_of_limit (by decide : (6:ℕ)<12) cuspThetaEisenstein_limit
      (EisensteinSeries.tendsto_E_atImInfty (k := 6))
  exact congrArg (fun f : ModularForm 𝒮ℒ 6 => f z) h

private def cuspThetaProductSquare (z : ℂ) : ℂ :=
  cuspComplexThetaTwo z^8*cuspComplexThetaThree z^8*cuspComplexThetaFour z^8/256

private theorem cuspThetaProductSquare_invert {z : ℂ} (hz : 0 < z.im) :
    cuspThetaProductSquare (-1/z) = z^12*cuspThetaProductSquare z := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_invert hz
  let J := (-I*z)^(1/2:ℂ)
  have hJ : J^8 = z^4 := by
    rw [show J^8 = (J^4)^2 by ring, show J^4 = -z^2 from cuspThetaJ_four z]
    ring
  change cuspComplexThetaTwo (-1/z) = J*cuspComplexThetaFour z at h₂
  change cuspComplexThetaThree (-1/z) = J*cuspComplexThetaThree z at h₃
  change cuspComplexThetaFour (-1/z) = J*cuspComplexThetaTwo z at h₄
  unfold cuspThetaProductSquare
  rw [h₂,h₃,h₄]
  simp only [mul_pow,hJ]
  ring

private theorem cuspThetaProductSquare_translate (z : ℂ) :
    cuspThetaProductSquare (z+1) = cuspThetaProductSquare z := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_translate z
  have hp : Complex.exp (π*I/4)^8 = 1 := by
    rw [← Complex.exp_nat_mul,
      show ((8:ℕ):ℂ)*((π:ℂ)*I/4) = 1*(2*π*I) by push_cast; ring]
    simpa only [Int.cast_one] using Complex.exp_int_mul_two_pi_mul_I 1
  unfold cuspThetaProductSquare
  rw [h₂,h₃,h₄,mul_pow,hp]
  ring

private def cuspThetaDeltaRatio (z : ℂ) : ℂ :=
  cuspThetaProductSquare z / ModularForm.eta z ^ 24

private theorem cuspThetaDeltaRatio_invert {z : ℂ} (hz : 0 < z.im) :
    cuspThetaDeltaRatio (-1/z) = cuspThetaDeltaRatio z := by
  let w : ℍ := ⟨z,hz⟩
  have hz₀ : z ≠ 0 := w.ne_zero
  have h := congrFun ModularForm.discriminant_S_invariant w
  rw [slash_S_apply] at h
  change ModularForm.eta ((-z)⁻¹)^24 * z^(-12:ℤ) = ModularForm.eta z^24 at h
  rw [inv_neg, ← one_div, ← neg_div, zpow_neg, zpow_ofNat] at h
  have hD := (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 12 hz₀)).mp h
  unfold cuspThetaDeltaRatio
  rw [cuspThetaProductSquare_invert hz,hD, mul_comm (ModularForm.eta z ^ 24),
    mul_div_mul_left _ _ (pow_ne_zero 12 hz₀)]

set_option backward.isDefEq.respectTransparency.types false in
private theorem cuspThetaDeltaRatio_translate {z : ℂ} (hz : 0 < z.im) :
    cuspThetaDeltaRatio (z+1) = cuspThetaDeltaRatio z := by
  let w : ℍ := ⟨z,hz⟩
  have h := congrFun ModularForm.discriminant_T_invariant w
  rw [SL_slash_apply,denom,modular_T_smul,ModularGroup.T] at h
  have hD : ModularForm.eta (z+1)^24 = ModularForm.eta z^24 := by
    simpa [w,ModularForm.discriminant,add_comm] using h
  simp only [cuspThetaDeltaRatio,cuspThetaProductSquare_translate,hD]

private theorem cuspThetaDeltaRatio_holo {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ cuspThetaDeltaRatio z := by
  obtain ⟨h₂,h₃,h₄⟩ := cuspComplexTheta_differentiableAt hz
  have hd := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 24
  have hn : ModularForm.eta z ^ 24 ≠ 0 := ModularForm.discriminant_ne_zero ⟨z,hz⟩
  unfold cuspThetaDeltaRatio
  apply DifferentiableAt.div _ hd hn
  unfold cuspThetaProductSquare
  fun_prop

private theorem cuspThetaDeltaRatio_limit :
    Tendsto (fun z : ℍ => cuspThetaDeltaRatio z) atImInfty (𝓝 1) := by
  have h₂ := cuspComplexTheta_normalized_two_limit.pow 8
  have h₃ := cuspComplexTheta_limit_three.pow 8
  have h₄ := cuspComplexTheta_limit_four.pow 8
  have h := ((h₂.mul h₃).mul h₄).div_const (256:ℂ)
  have h₀ := h.div ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow (by simp)
  have hlim : (2:ℂ)^8*1^8*1^8/256/1 = 1 := by norm_num
  rw [hlim] at h₀
  refine h₀.congr fun z => ?_
  change (jacobiTheta₂ ((z:ℂ)/2) z^8 * cuspComplexThetaThree z^8 *
    cuspComplexThetaFour z^8 / 256) / (∏' n : ℕ, (1-ModularForm.eta_q n z)^24) =
    cuspThetaProductSquare (z:ℂ) / ModularForm.discriminant z
  unfold cuspThetaProductSquare
  rw [ModularForm.discriminant_eq_q_prod z, cuspComplexThetaTwo, mul_pow,
    ← Complex.exp_nat_mul, Function.Periodic.qParam]
  simp only [ofReal_one, div_one]
  have he : ((8:ℕ):ℂ) * ((π:ℂ)*I*(z:ℂ)/4) = 2*π*I*(z:ℂ) := by push_cast; ring
  rw [he]
  have hn := Complex.exp_ne_zero (2*π*I*(z:ℂ))
  rw [show Complex.exp (2*π*I*(z:ℂ))*jacobiTheta₂ ((z:ℂ)/2) z^8 *
      cuspComplexThetaThree z^8*cuspComplexThetaFour z^8/256 =
      Complex.exp (2*π*I*(z:ℂ))*(jacobiTheta₂ ((z:ℂ)/2) z^8*
        cuspComplexThetaThree z^8*cuspComplexThetaFour z^8/256) by ring,
    mul_div_mul_left _ _ hn]

private def cuspThetaDeltaRatioForm : ModularForm 𝒮ℒ 0 :=
  cuspLevelOneFromST cuspThetaDeltaRatio 0 (fun _ => cuspThetaDeltaRatio_holo)
    (fun z hz => by simpa only [zpow_zero,mul_one,one_mul] using cuspThetaDeltaRatio_invert hz)
    (fun _ => cuspThetaDeltaRatio_translate) cuspThetaDeltaRatio_limit

private def cuspThetaOneForm : ModularForm 𝒮ℒ 0 :=
  cuspLevelOneFromST (fun _ => 1) 0 (fun _ _ => differentiableAt_const _)
    (by simp) (by simp) tendsto_const_nhds

theorem cuspThetaProductSquare_eq_discriminant (z : ℍ) :
    cuspThetaProductSquare z = ModularForm.discriminant z := by
  have heq : cuspThetaDeltaRatioForm = cuspThetaOneForm :=
    cuspLevelOne_eq_of_limit (by decide : (0:ℕ)<12) cuspThetaDeltaRatio_limit tendsto_const_nhds
  have h := congrArg (fun f : ModularForm 𝒮ℒ 0 => f z) heq
  change cuspThetaProductSquare z / ModularForm.discriminant z = 1 at h
  have h' := (div_eq_iff (ModularForm.discriminant_ne_zero z)).mp h
  simpa only [one_mul] using h'


end
end PersymmetricExtremals.Chains.SineContinuum
