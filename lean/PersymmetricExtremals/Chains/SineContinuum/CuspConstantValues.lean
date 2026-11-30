import PersymmetricExtremals.Chains.SineContinuum.CuspThetaSplit
import PersymmetricExtremals.Chains.SineContinuum.CuspThetaMellin
import PersymmetricExtremals.Chains.SineContinuum.CuspTriangleMellin
import PersymmetricExtremals.Chains.SineContinuum.CuspFastTail

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set
open scoped Real Topology

noncomputable section

private theorem cuspCpow_quarter_neg (s : ℂ) :
    (((1/4 : ℝ) : ℂ)^(-s)) = (4 : ℂ)^s := by
  rw [show ((1/4 : ℝ) : ℂ) = (4:ℂ)⁻¹ by norm_num,
    cpow_neg, Complex.inv_cpow _ _ (by
      rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_pos.ne), inv_inv]

theorem cuspTwist_mellin_scaled (s : ℂ) :
    mellin (fun r : ℝ => cuspTwist (cuspImaginary (r/4))) s = (4:ℂ)^s*cuspMTwist s := by
  have h := mellin_comp_mul_left (cuspTwist ∘ cuspImaginary) s (show (0:ℝ)<1/4 by norm_num)
  simpa only [Function.comp_apply,show ∀ r : ℝ, (1/4)*r=r/4 by intro r; ring,
    cuspCpow_quarter_neg,smul_eq_mul,cuspMTwist] using h


private theorem cuspThetaEnergyCore_split_transform (s : ℂ) :
    HasMellin cuspEisensteinAxis s
      ((4:ℂ)^s*cuspMTwist s-mellin (fun r => (cuspThetaEnergyCore r:ℂ)) s) := by
  let f : ℝ → ℂ := fun r => (cuspTwist ∘ cuspImaginary) ((1/4)*r)
  let g : ℝ → ℂ := fun r => cuspThetaEnergyCore r
  have hf : MellinConvergent f s :=
    (MellinConvergent.comp_mul_left (by norm_num : 0<(1/4:ℝ))).mpr (cuspMTwist_convergent s)
  have hg : MellinConvergent g s := cuspThetaEnergyCore_mellin_data.1 s
  have h := hasMellin_sub hf hg
  have heq : EqOn (fun r : ℝ => (r:ℂ)^(s-1) • cuspEisensteinAxis r)
      (fun r : ℝ => (r:ℂ)^(s-1) • (f r-g r)) (Ioi 0) := by
    intro r hr
    change 0 < r at hr
    have h₀ := cuspThetaEisenstein_split hr
    apply congrArg (fun x : ℂ => (r:ℂ)^(s-1) • x)
    change cuspEisensteinAxis r = cuspTwist (cuspImaginary ((1/4)*r)) - cuspThetaEnergyCore r
    rw [show (1/4 : ℝ)*r = r/4 by ring, h₀]
    abel
  constructor
  · rw [MellinConvergent, integrableOn_congr_fun heq measurableSet_Ioi]
    exact h.1
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq, ← mellin, h.2]
    have hscale : mellin f s = (4:ℂ)^s*cuspMTwist s := by
      simpa only [f,Function.comp_apply,show ∀ r : ℝ, (1/4)*r=r/4 by intro r; ring] using
        cuspTwist_mellin_scaled s
    rw [hscale]

theorem cuspEisensteinAxis_mellin_entire : Differentiable ℂ (mellin cuspEisensteinAxis) := by
  have h : mellin cuspEisensteinAxis = fun s =>
      (4:ℂ)^s * cuspMTwist s - mellin (fun r => (cuspThetaEnergyCore r:ℂ)) s :=
    funext fun s => (cuspThetaEnergyCore_split_transform s).2
  rw [h]
  exact ((differentiable_id.const_cpow (.inl (by norm_num))).mul cuspMTwist_entire).sub
    cuspThetaEnergyCore_mellin_data.2

theorem cuspEisensteinAxis_mellin_convergent (s : ℂ) : MellinConvergent cuspEisensteinAxis s :=
  (cuspThetaEnergyCore_split_transform s).1

private theorem cuspCharacter_nontrivial : cuspDirichletCharacter ≠ 1 := by
  intro h
  have h₃ := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3:ZMod 4)) h
  have hn : cuspDirichletCharacter (3:ZMod 4) = -1 := by
    norm_num [cuspDirichletCharacter, MulChar.ringHomComp_apply, ZMod.χ₄_apply]
  rw [hn] at h₃
  have h₁ : (1:DirichletCharacter ℂ 4) (3:ZMod 4) = 1 :=
    MulChar.one_apply (by
      change IsUnit ((3:ℕ):ZMod 4)
      exact (ZMod.isUnit_iff_coprime 3 4).mpr (by decide))
  rw [h₁] at h₃
  norm_num at h₃

private theorem cuspCharacterL_entire : Differentiable ℂ cuspDirichletCharacter.LFunction :=
  DirichletCharacter.differentiable_LFunction cuspCharacter_nontrivial

private theorem cuspEntire_eq_of_re_gt {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 7 < s.re → f s = g s) : f = g := by
  refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) (z₀ := (8 : ℂ)) ?_
  have hn : {s : ℂ | 7 < s.re} ∈ 𝓝 (8 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (8 : ℂ) ∈ {s : ℂ | 7 < s.re})
  exact Filter.mem_of_superset hn h

private theorem cuspGamma_ne_zero_right {s : ℂ} (hs : 0 < s.re) : Gamma s ≠ 0 :=
  Gamma_ne_zero fun n h => by
    have hn := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem cuspGamma_differentiable_right {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gamma s :=
  differentiableAt_Gamma s fun n h => by
    have hn := congrArg Complex.re h
    simp only [neg_re,natCast_re] at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem cuspEisenstein_mellin_right_holo :
    DifferentiableOn ℂ (fun s : ℂ => Gamma s * (2/(π:ℂ))^s *
      cuspDirichletCharacter.LFunction s * cuspDirichletCharacter.LFunction (s-5))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (2/(π:ℂ))^z) s :=
    differentiableAt_id.const_cpow (.inl (div_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)))
  exact (((cuspGamma_differentiable_right hs).mul hpow).mul (cuspCharacterL_entire s)).mul
    ((cuspCharacterL_entire (s-5)).comp s (differentiableAt_id.sub_const 5))

private theorem cuspEisenstein_mellin_normalized_eq (s : ℂ) :
    mellin cuspEisensteinAxis s / Gamma s = (2/(π:ℂ))^s *
      cuspDirichletCharacter.LFunction s * cuspDirichletCharacter.LFunction (s-5) := by
  have h₁ : Differentiable ℂ (fun s => mellin cuspEisensteinAxis s / Gamma s) := by
    simp only [div_eq_mul_inv]
    exact cuspEisensteinAxis_mellin_entire.mul Complex.differentiable_one_div_Gamma
  have hpow : Differentiable ℂ (fun s : ℂ => (2/(π:ℂ))^s) :=
    differentiable_id.const_cpow (.inl (div_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have h₂ := (hpow.mul cuspCharacterL_entire).mul
    (cuspCharacterL_entire.comp (differentiable_id.sub_const 5))
  have h := cuspEntire_eq_of_re_gt h₁ h₂ (fun z hz => by
    rw [cuspEisensteinAxis_mellin_of_re_gt hz]
    field_simp [cuspGamma_ne_zero_right (by linarith : 0 < z.re)]
    rfl)
  exact congrFun h s

theorem cuspEisensteinAxis_mellin_right {s : ℂ} (hs : 0 < s.re) :
    mellin cuspEisensteinAxis s = Gamma s*(2/(π:ℂ))^s *
      cuspDirichletCharacter.LFunction s * cuspDirichletCharacter.LFunction (s-5) := by
  have h := (div_eq_iff (cuspGamma_ne_zero_right hs)).mp (cuspEisenstein_mellin_normalized_eq s)
  linear_combination h

theorem cuspEisensteinAxis_mellin_three : mellin cuspEisensteinAxis 3 = -(1:ℂ)/4 := by
  have hΓ : Gamma 3 = 2 := by simp [Nat.factorial]
  rw [cuspEisensteinAxis_mellin_right (by norm_num),hΓ,cuspDirichletCharacter_L_three,
    show (3:ℂ)-5 = -2 by norm_num,cuspDirichletCharacter_L_neg_two,cpow_ofNat]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  norm_num

theorem cSin_eq_thetaEnergyCore_mellin :
    (cSin : ℂ) = mellin (fun r => (cuspThetaEnergyCore r:ℂ)) 3 := by
  rw [cSin_eq_thetaIntegral, ofReal_mul, ofReal_ofNat, ← integral_complex_ofReal, ← integral_const_mul, mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [show (3:ℂ)-1=2 by norm_num,cpow_ofNat,smul_eq_mul,cuspThetaEnergyCore,
    thetaEnergyAt,ofReal_mul,ofReal_ofNat,ofReal_pow]
  ring

theorem cSin_eq_fourth_add_twisted_mellin :
    (cSin : ℂ) = 1/4 + 64*cuspMTwist 3 := by
  have h := (cuspThetaEnergyCore_split_transform 3).2
  rw [cuspEisensteinAxis_mellin_three, ← cSin_eq_thetaEnergyCore_mellin,
    cpow_ofNat, show (4:ℂ)^3=64 by norm_num] at h
  linear_combination h

theorem cSin_eq_fourth_add_mellin : (cSin : ℂ) = 1/4 + 64*cuspM 2 := by
  rw [← cuspM_twist_three_eq_two]
  exact cSin_eq_fourth_add_twisted_mellin

theorem cSin_eq_untwisted_L_two :
    (cSin:ℂ) = 1/4+(16/(π:ℂ)^2)*cuspL 2 := by
  have hΓ : Gamma 2 = 1 := by simp
  rw [cSin_eq_fourth_add_mellin,cuspL,hΓ, cpow_ofNat,div_one]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem cSin_eq_untwisted_L_four :
    (cSin:ℂ) = 1/4+(96/(π:ℂ)^4)*cuspL 4 := by
  rw [cSin_eq_untwisted_L_two,cuspL_two_eq_four]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem cSin_eq_twisted_L_three :
    (cSin:ℂ) = 1/4+(16/(π:ℂ)^3)*cuspLTwist 3 := by
  have hΓ : Gamma 3 = 2 := by simp [Nat.factorial]
  rw [cSin_eq_fourth_add_twisted_mellin,cuspLTwist,hΓ,cpow_ofNat]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem cSin_fast_hasSum :
    HasSum (fun k : ℕ => cuspFastSummand k) ((cSin:ℂ)-1/4) := by
  rw [cSin_eq_fourth_add_mellin,add_sub_cancel_left]
  refine (cuspM_two_fast_hasSum.mul_left 64).congr_fun fun k => ?_
  simp only [cuspFastSummand,mul_assoc]


theorem cSin_fast_truncation_error :
    ‖(cSin:ℂ) - (1/4+∑ k ∈ Finset.range 5, cuspFastSummand k)‖ < (1/10^11:ℝ) := by
  rw [cSin_eq_fourth_add_mellin]
  exact cuspFastSummand_truncation_error

/-- Mellin-normalized lattice value with theta exponents (6, 0, 6). -/
def cuspLatticeValue (s : ℂ) : ℂ :=
  (π:ℂ)^s / Gamma s * mellin (fun r => ((thetaTwo r^6*thetaFour r^6:ℝ):ℂ)) s

private theorem cuspCpow_positive_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℂ) :
    ((a:ℂ)*(b:ℂ))^s = (a:ℂ)^s*(b:ℂ)^s :=
  Complex.mul_cpow_ofReal_nonneg ha hb s

theorem cuspLatticeValue_eq (s : ℂ) :
    cuspLatticeValue s = (2:ℂ)^(s-2) *
      (cuspLTwist s-cuspDirichletCharacter.LFunction s*cuspDirichletCharacter.LFunction (s-5)) := by
  let f : ℝ → ℂ := fun r => (thetaTwo r^6*thetaFour r^6:ℝ)
  have hf : MellinConvergent f s := by
    have h := (cuspThetaEnergyCore_mellin_data.1 s).const_smul (1/4:ℂ)
    convert h using 1
    funext r
    simp only [f,smul_eq_mul,cuspThetaEnergyCore,ofReal_mul,ofReal_ofNat]
    ring
  have hcore : mellin (fun r => (cuspThetaEnergyCore r:ℂ)) s = 4*mellin f s := by
    simpa only [cuspThetaEnergyCore,f,ofReal_mul,ofReal_ofNat,smul_eq_mul,mul_assoc] using
      (hasMellin_const_smul hf (4:ℂ)).2
  have h := congrArg (fun t : ℂ => t / Gamma s) (cuspThetaEnergyCore_split_transform s).2
  change mellin cuspEisensteinAxis s / Gamma s = _ at h
  rw [cuspEisenstein_mellin_normalized_eq s,hcore] at h
  have hpow₀ : (π:ℂ)^s*(2/(π:ℂ))^s = (2:ℂ)^s := by
    have h := cuspCpow_positive_product Real.pi_pos.le (by positivity : 0 ≤ 2/π) s
    rw [ofReal_div,ofReal_ofNat,show (π:ℂ)*(2/(π:ℂ))=2 by field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]] at h
    exact h.symm
  have hpow₁ : (π:ℂ)^s*(4:ℂ)^s = (2:ℂ)^s*(2*(π:ℂ))^s := by
    have h₁ := cuspCpow_positive_product Real.pi_pos.le (by norm_num : (0:ℝ)≤4) s
    have h₂ := cuspCpow_positive_product (by norm_num : (0:ℝ)≤2) (by positivity : 0≤2*π) s
    simp only [ofReal_ofNat,ofReal_mul] at h₁ h₂
    rw [← h₁, ← h₂, show (π:ℂ)*4=2*(2*(π:ℂ)) by ring]
  have hpow₂ : (2:ℂ)^(s-2)*4 = (2:ℂ)^s := by
    rw [Complex.cpow_sub _ _ (by norm_num),cpow_ofNat]
    norm_num
  have H : (π:ℂ)^s/Gamma s * (4*mellin f s) =
      (2:ℂ)^s * (cuspLTwist s -
        cuspDirichletCharacter.LFunction s*cuspDirichletCharacter.LFunction (s-5)) := by
    rw [cuspLTwist]
    simp only [div_eq_mul_inv] at h hpow₀ ⊢
    linear_combination (π:ℂ)^s*h -
      (cuspDirichletCharacter.LFunction s*cuspDirichletCharacter.LFunction (s-5))*hpow₀ +
      (cuspMTwist s*(Gamma s)⁻¹)*hpow₁
  unfold cuspLatticeValue
  change (π:ℂ)^s / Gamma s * mellin f s = _
  rw [← mul_left_inj' (show (4:ℂ)≠0 by norm_num)]
  linear_combination H-hpow₂*(cuspLTwist s -
    cuspDirichletCharacter.LFunction s*cuspDirichletCharacter.LFunction (s-5))


theorem cSin_eq_latticeValue :
    (cSin:ℂ) = (8/(π:ℂ)^3)*cuspLatticeValue 3 := by
  let f : ℝ → ℂ := fun r => (thetaTwo r^6*thetaFour r^6:ℝ)
  have hf : MellinConvergent f 3 := by
    have h := (cuspThetaEnergyCore_mellin_data.1 3).const_smul (1/4:ℂ)
    convert h using 1
    funext r
    simp only [f,smul_eq_mul,cuspThetaEnergyCore,ofReal_mul,ofReal_ofNat]
    ring
  have hcore : mellin (fun r => (cuspThetaEnergyCore r:ℂ)) 3 = 4*mellin f 3 := by
    simpa only [cuspThetaEnergyCore,f,ofReal_mul,ofReal_ofNat,smul_eq_mul,mul_assoc] using
      (hasMellin_const_smul hf (4:ℂ)).2
  have hΓ : Gamma 3 = 2 := by simp [Nat.factorial]
  rw [cSin_eq_thetaEnergyCore_mellin, hcore, cuspLatticeValue,hΓ,cpow_ofNat]
  change 4*mellin f 3 = _
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring


end
end PersymmetricExtremals.Chains.SineContinuum
