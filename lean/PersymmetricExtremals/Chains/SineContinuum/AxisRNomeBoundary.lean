import PersymmetricExtremals.Chains.SineContinuum.AxisAppellPairing

/-! The real-axis boundary expressions for the quartic kernel. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter Real Set
open scoped Topology

theorem axisR_q_second_deriv {u : ℝ} (hu : 0 < u) :
    let a := axisAOne u
    let ap := deriv axisAOne u
    let app := deriv (deriv axisAOne) u
    let ell := axisEll u
    2*π^2*deriv (deriv axisR) u =
      (ap^2+a*app)*(ell^2-π^2)-6*ap*ell+4 := by
  let a := axisAOne
  let ell := axisEll
  have ha := (axisSquare_differentiable₃ axisPsiOne_secondOrder u hu).1.hasDerivAt
  have hap := (axisSquare_differentiable₃ axisPsiOne_secondOrder u hu).2.1.hasDerivAt
  have hl := axisEll_hasDerivAt hu
  have hA : HasDerivAt a (deriv a u) u := ha
  have hA' : HasDerivAt (deriv a) (deriv (deriv a) u) u := hap
  have hEll : HasDerivAt ell (-2/a u) u := hl
  have hD := hA.mul ((hA'.mul ((hEll.pow 2).sub_const (π^2))).sub (hEll.const_mul 2))
  have hE : (fun x => 2*π^2*deriv axisR x) =ᶠ[𝓝 u]
      fun x => a x*(deriv a x*(ell x^2-π^2)-2*ell x) :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono
      (fun _ hx => (axis_q_first_derivatives hx).2)
  have h := (((axisR_differentiable₃ u hu).2.1.hasDerivAt.const_mul (2*π^2)).deriv).symm.trans
    (hD.congr_of_eventuallyEq hE).deriv
  change 2*π^2*deriv (deriv axisR) u =
    (deriv a u^2+a u*deriv (deriv a) u)*(ell u^2-π^2)-6*deriv a u*ell u+4
  refine h.trans ?_
  have hANe : a u ≠ 0 := (axisA_pos hu).1.ne'
  norm_num [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp [hANe]
  ring

theorem axisR_rho_second_deriv {u : ℝ} (hu : 0 < u) :
    let a := axisATwo u
    let ap := deriv axisATwo u
    let app := deriv (deriv axisATwo) u
    let s := axisPeriod u
    (-deriv (deriv axisR) u =
      ap/2*(ap*(s^4-s^2)+(4*s^3-2*s)/π) + a*app/2*(s^4-s^2) +
        ap*(4*s^3-2*s)/π+(12*s^2-2)/π^2) := by
  let a := axisATwo
  let s := axisPeriod
  have hA : HasDerivAt a (deriv a u) u := (axisSquare_differentiable₃ axisPsiTwo_secondOrder u hu).1.hasDerivAt
  have hA' : HasDerivAt (deriv a) (deriv (deriv a) u) u :=
    (axisSquare_differentiable₃ axisPsiTwo_secondOrder u hu).2.1.hasDerivAt
  have hs : HasDerivAt s (2/(π*a u)) u := axisPeriod_hasDerivAt hu
  have hD := (hA.div_const 2).mul ((hA'.mul ((hs.pow 4).sub (hs.pow 2))).add
    ((((hs.pow 3).const_mul 4).sub (hs.const_mul 2)).div_const π))
  have hE : (fun x => -deriv axisR x) =ᶠ[𝓝 u]
      (fun x => a x/2*(deriv a x*(s x^4-s x^2)+(4*s x^3-2*s x)/π)) :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono (fun x hx => by
      change -deriv axisR x = _
      rw [axisR_neg_derivative_formula hx]
      dsimp [a,s]
      ring)
  have h := ((axisR_differentiable₃ u hu).2.1.hasDerivAt.neg.deriv).symm.trans
    (hD.congr_of_eventuallyEq hE).deriv
  change -deriv (deriv axisR) u =
    deriv a u/2*(deriv a u*(s u^4-s u^2)+(4*s u^3-2*s u)/π) +
      a u*deriv (deriv a) u/2*(s u^4-s u^2)+deriv a u*(4*s u^3-2*s u)/π+(12*s u^2-2)/π^2
  refine h.trans ?_
  have hANe : a u ≠ 0 := (axisA_pos hu).2.ne'
  norm_num [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp [pi_ne_zero,hANe]
  ring

theorem axis_q_boundary_geometry {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    1 ≤ axisEll u ∧
    8*exp (-(axisEll u/2)) ≤ axisAOne u ∧ axisAOne u ≤ 128*exp (-(axisEll u/2)) ∧ axisAOne u ≤ sinh u ∧
    sinh u ≤ 16*axisAOne u := by
  let q := axisNome u
  obtain ⟨he,hq,hqr⟩ := axisKernel_small_q_range hu hb
  have hq' : q ∈ Ioo 0 1 := ⟨hq,hqr.trans_lt nomeKernelRadius_mem.2⟩
  obtain ⟨hτ₀,hτ₁⟩ := axisKernel_small_tau_bounds hq hqr
  have hEll : 1 ≤ axisEll u := (by linarith only [axisEllCutoff_lower] : (1:ℝ) ≤ axisEllCutoff).trans he
  have hθ := thetaFourNome_alternating_bounds hq'
  have hθ₀ : (1/2:ℝ) ≤ thetaFourNome q := by
    change q ≤ 1/72 at hqr
    linarith only [hθ.1,hqr]
  have hθ₄L : (1/16:ℝ) ≤ thetaFourNome q^4 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hθ₀ 4
    norm_num at h ⊢
    exact h
  have hθ₄U : thetaFourNome q^4 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by linarith only [hθ₀]) hθ.2.2 4
  have hA : axisAOne u = thetaFourNome q^4*sinh u :=
    (div_eq_iff (sinh_pos_iff.mpr hu).ne').1 (axis_nome_modes hu).2.2.1
  have hE : sqrt q = exp (-(axisEll u/2)) := by unfold q axisNome; rw [← exp_half,neg_div]
  refine ⟨hEll,?_,?_,?_,?_⟩
  · rw [(axis_nome_modes hu).2.1,show sqrt (axisNome u)=sqrt q from rfl,hE]
    exact le_mul_of_one_le_right (by positivity) hτ₀
  · rw [(axis_nome_modes hu).2.1,show sqrt (axisNome u)=sqrt q from rfl,hE]
    have h := mul_le_mul_of_nonneg_left hτ₁ (show 0 ≤ 8*exp (-(axisEll u/2)) by positivity)
    linarith only [h]
  · rw [hA]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ₄U (sinh_pos_iff.mpr hu).le
  · rw [hA]
    have h := mul_le_mul_of_nonneg_right hθ₄L (sinh_pos_iff.mpr hu).le
    linarith only [h]

theorem axis_rho_boundary_geometry {u : ℝ} (hu : 0 < u) (hb : axisUB ≤ u) :
    1 ≤ axisTailT u ∧ axisPeriod u ≤ axisTailT u ∧
    1 ≤ axisATwo u ∧ axisATwo u ≤ 2 ∧ (sinh u)⁻¹ ≤ 256*exp (-axisTailT u) := by
  let r := axisComplementNome u
  obtain ⟨hr₁,hy,ht,_⟩ := axis_complement_cutoff hu hb
  have hr : 0 < r := exp_pos _
  obtain ⟨hP,hP',_,_,_,_,_⟩ := nome_complement_bounds hr hr₁ hy
  have ha₁ : 1 ≤ axisATwo u := by
    rw [(axis_nome_modes hu).2.2.2.2.2.1]
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (19/20:ℝ)) hP 2
    linarith only [h]
  have ha₂ : axisATwo u ≤ 2 := by
    rw [(axis_nome_modes hu).2.2.2.2.2.1]
    have h := pow_le_pow_left₀ (nomePi_pos hu).le hP' 2
    linarith only [h]
  have ht₁ : 1 ≤ axisTailT u := by
    rw [axisPeriod_cutoff_identity] at ht
    change axisEllCutoff-2 ≤ axisTailT u at ht
    linarith only [ht,axisEllCutoff_lower]
  have hs := axisPeriod_pos hu
  have hst : axisPeriod u ≤ axisTailT u := le_mul_of_one_le_left hs.le (by linarith [pi_gt_d2])
  have hr' : r < 1 := hr₁.trans (by norm_num)
  have hσ₀ : 0 < sigma₁ r := zero_lt_one.trans_le (sigma₁_lower hr.le hr')
  have hσ : sigma₁ r ≤ 2 := (sigma₁_upper hr.le hr').trans
    ((inv_le_iff_one_le_mul₀ (sub_pos.mpr hr')).2 (by linarith only [hr₁]))
  refine ⟨ht₁,hst,ha₁,ha₂,?_⟩
  rw [axisTail_nome_eq,axisTail_sinh_nome hu]
  change (axisATwo u/(16*r*sigma₁ r^4))⁻¹ ≤ 256*r
  rw [inv_div]
  calc
    _ ≤ 16*r*sigma₁ r^4 := div_le_self (by positivity) ha₁
    _ ≤ 16*r*2^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ₀.le hσ 4) (by positivity)
    _ = _ := by ring

end

end PersymmetricExtremals.Chains.SineContinuum
