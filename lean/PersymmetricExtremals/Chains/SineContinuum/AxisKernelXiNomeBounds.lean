import PersymmetricExtremals.Chains.SineContinuum.AxisKernelWeightBounds

/-! Absolute bounds for the kernel after multiplication by the nome Jacobian factors. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open PowerSeries Real Set

private theorem bound_abs_mul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg hx hy (abs_nonneg _) ((abs_nonneg _).trans hy)

private theorem bound_abs_sub {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := by
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add hx (by simpa only [abs_neg] using hy))

private theorem eval_abs_le_radius {f g : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    (hg : PolynomialCoefficientBound g) (hfg : CoefficientMajorant f g)
    {q : ℝ} (hq : 0 ≤ q) (hr : q ≤ nomeKernelRadius) :
    |nomeSeriesEval f q| ≤ nomeSeriesEval g nomeKernelRadius := by
  simpa only [nomeSeriesTail,nomeSeriesEval,scalarPowerSeries,add_zero,pow_zero,one_mul] using
    nomeSeriesTail_le hf hg hfg hq nomeKernelRadius_mem.1 nomeKernelRadius_mem.2 hr 0

private theorem nomeKernel_abs_bounds {q : ℝ} (hq : 0 < q) (hr : q ≤ nomeKernelRadius) :
    |nomeKernelC q| ≤ 18 ∧ |nomeKernelE q| ≤ 45 ∧ |nomeKernelP q| ≤ 2 := by
  have hm : q ∈ Ioo 0 1 := ⟨hq,hr.trans_lt nomeKernelRadius_mem.2⟩
  obtain ⟨hc,he,hp⟩ := nomeKernel_majorants_at_radius
  rw [← nomeKernelCSeries_eval hm,← nomeKernelESeries_eval hm,← nomeKernelPSeries_eval hm]
  exact ⟨(eval_abs_le_radius kernelCSeries_bound kernelCMajorantSeries_bound kernelCSeries_majorant hq.le hr).trans
      (hc.le.trans (by norm_num)),
    (eval_abs_le_radius kernelESeries_bound kernelEMajorantSeries_bound kernelESeries_majorant hq.le hr).trans
      (he.le.trans (by norm_num)),
    (eval_abs_le_radius kernelPSeries_bound kernelPSeries_bound kernelPSeries_majorant hq.le hr).trans
      (hp.le.trans (by norm_num))⟩

theorem axisXi_small_nome_bound {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    |axisAOne u*axisXi u| ≤ 120*axisEll u^2 := by
  let ell := axisEll u
  let q := axisNome u
  obtain ⟨hell,hq,hqr⟩ := axisKernel_small_q_range hu hb
  obtain ⟨hc,he,hp⟩ := nomeKernel_abs_bounds hq hqr
  have hτ := (axisKernel_small_tau_bounds hq hqr).1
  have hL : 1 ≤ ell := (by linarith only [axisEllCutoff_lower] : (1:ℝ) ≤ axisEllCutoff).trans hell
  have hL₂ : ell ≤ ell^2 := by nlinarith only [mul_le_mul_of_nonneg_right hL (zero_le_one.trans hL)]
  have hBase : 0 ≤ ell^2-π^2 := (mul_nonneg two_pos.le (zero_le_one.trans hL)).trans
    (axisEll_square_comparison hell)
  have hSub : |ell^2-π^2| ≤ ell^2 := by rw [abs_of_nonneg hBase]; exact sub_le_self _ (sq_nonneg _)
  have hL' : |ell| ≤ ell^2 := by rwa [abs_of_nonneg (zero_le_one.trans hL)]
  have hN : |axisNomeNumerator ell| ≤ 120*ell^2 := by
    unfold axisNomeNumerator
    change |(ell^2-π^2)*nomeKernelC q-ell*nomeKernelE q+24*nomeKernelP q| ≤ _
    have h24 : |(24:ℝ)| ≤ 24 := by norm_num
    have hP : |24*nomeKernelP q| ≤ 48*ell^2 := by
      have hh := bound_abs_mul h24 hp
      have hOne : 1 ≤ ell^2 := hL.trans hL₂
      linarith only [hh,hOne]
    have hFirst := bound_abs_sub (bound_abs_mul hSub hc) (bound_abs_mul hL' he)
    exact (abs_add_le _ _).trans ((add_le_add hFirst hP).trans (by linarith only [sq_nonneg ell]))
  have hEq : axisNomeNumerator ell = -(4*π^2*nomeTau q^3)*(axisAOne u*axisXi u) := by
    rw [← axisNomeNumerator_eq hu,axisXi_eq_one_to_uB hu hb]
    dsimp [q]
    ring
  have hπ : 1 ≤ π := by linarith [pi_gt_d2]
  have hF : 1 ≤ 4*π^2*nomeTau q^3 := by
    have hπ₂ : (1:ℝ) ≤ π^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hπ 2
    have hτ₃ : (1:ℝ) ≤ nomeTau q^3 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hτ 3
    have h := mul_le_mul_of_nonneg hπ₂ hτ₃ zero_le_one (zero_le_one.trans hτ₃)
    linarith only [h]
  rw [hEq,abs_mul,abs_neg,abs_of_nonneg (zero_le_one.trans hF)] at hN
  exact (le_mul_of_one_le_left (abs_nonneg _) hF).trans hN

private theorem bound_abs_div_pi {x A : ℝ} (h : |x| ≤ A) (k : ℕ) : |x/π^k| ≤ A := by
  have hπ : 1 ≤ π := by linarith [pi_gt_d2]
  have hp : (1:ℝ) ≤ π^k := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hπ k
  rw [abs_div,abs_of_nonneg (pow_nonneg pi_pos.le k)]
  exact (div_le_self (abs_nonneg _) hp).trans h

theorem axisXi_large_nome_bound {u : ℝ} (hu : 0 < u) (hb : axisUB ≤ u) :
    |axisATwo u*axisXi u| ≤ 500*axisTailT u^4 := by
  let r := axisComplementNome u
  let s := axisPeriod u
  let t := axisTailT u
  let P := nomePi r
  let P₁ := nomePiOne r
  let P₂ := nomePiTwo r
  let Θ := (thetaThreeNome r^4+thetaFourNome r^4)*thetaTwoNome r^8
  obtain ⟨hr,hy,ht,_⟩ := axis_complement_cutoff hu hb
  obtain ⟨hPlo,hPhi,hP₁lo,hP₁hi,hP₂lo,hP₂hi,hΘhi⟩ := nome_complement_bounds (exp_pos _) hr hy
  have hP₀ : 0 ≤ P := by change 19/20 ≤ P at hPlo; linarith
  have hP₁₀ : 0 ≤ P₁ := hP₁lo.le
  have hP₁ : |P₁| ≤ 1 := by
    rw [abs_of_nonneg hP₁₀]
    change P₁ ≤ 32*r^2 at hP₁hi
    change r^2 < 1/96 at hy
    linarith only [hP₁hi,hy]
  have hP₂ : |P₂| ≤ 1 := by
    have hP₂₀ : P₂ ≤ 0 := neg_nonneg.mp hP₂lo.le
    rw [abs_of_nonpos hP₂₀]
    change -P₂ ≤ 72*r^2 at hP₂hi
    change r^2 < 1/96 at hy
    linarith only [hP₂hi,hy]
  have hΘ : |Θ| ≤ 8 := by
    rw [abs_of_nonneg (by dsimp [Θ]; positivity)]
    change Θ ≤ 750*r^2 at hΘhi
    change r^2 < 1/96 at hy
    linarith only [hΘhi,hy]
  have hp : |P| ≤ 1 := (abs_of_nonneg hP₀).trans_le hPhi
  have hpPow (k : ℕ) : |P^k| ≤ 1 := by
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg P) hp k
  have hP₁sq : |P₁^2| ≤ 1 := by
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg P₁) hP₁ 2
  have hs : 0 ≤ s := (axisPeriod_pos hu).le
  have ht₁ : 1 ≤ t := by
    have h := (axisPeriod_cutoff_identity ▸ ht : axisEllCutoff-2 ≤ t)
    linarith only [h,axisEllCutoff_lower]
  have hst : s ≤ t := by
    have hπ : 1 ≤ π := by linarith [pi_gt_d2]
    exact le_mul_of_one_le_left hs hπ
  have hPow (k : ℕ) (hk : k ≤ 4) : s^k ≤ t^4 :=
    (pow_le_pow_left₀ hs hst k).trans (pow_le_pow_right₀ ht₁ hk)
  have h₀ : 1 ≤ t^4 := by simpa only [pow_zero] using hPow 0 (by decide)
  have h₁ : s ≤ t^4 := by simpa only [pow_one] using hPow 1 (by decide)
  have h₂ := hPow 2 (by decide)
  have h₃ := hPow 3 (by decide)
  have h₄ := hPow 4 le_rfl
  have hS : |s| ≤ t^4 := (abs_of_nonneg hs).trans_le h₁
  have hS₁ : |1-6*s^2| ≤ 7*t^4 := by
    have h := bound_abs_sub (le_refl |(1:ℝ)|) (le_refl |6*s^2|)
    rw [abs_one,abs_of_nonneg (by positivity : 0 ≤ 6*s^2)] at h
    exact h.trans (by linarith only [h₀,h₂])
  have hS₂ : |2*s-4*s^3| ≤ 6*t^4 := by
    have h := bound_abs_sub (le_refl |2*s|) (le_refl |4*s^3|)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*s),abs_of_nonneg (by positivity : 0 ≤ 4*s^3)] at h
    exact h.trans (by linarith only [h₁,h₃])
  have hS₃ : |s^2*(1-s^2)| ≤ 2*t^4 := by
    rw [mul_sub,mul_one,show s^2*s^2=s^4 by ring]
    have h := bound_abs_sub (le_refl |s^2|) (le_refl |s^4|)
    rw [abs_of_nonneg (by positivity : 0 ≤ s^2),abs_of_nonneg (by positivity : 0 ≤ s^4)] at h
    exact h.trans (by linarith only [h₂,h₄])
  have hS₄ : |s-2*s^3| ≤ 3*t^4 := by
    have h := bound_abs_sub (le_refl |s|) (le_refl |2*s^3|)
    rw [abs_of_nonneg hs,abs_of_nonneg (by positivity : 0 ≤ 2*s^3)] at h
    exact h.trans (by linarith only [h₁,h₃])
  have hTerm₁ : |32*P^3*s/π^3| ≤ 32*t^4 := by
    apply bound_abs_div_pi _ 3
    simpa using bound_abs_mul (bound_abs_mul (show |(32:ℝ)| ≤ 32 by norm_num) (hpPow 3)) hS
  have hTerm₂ : |4/π^2*P^2*P₁*(1-6*s^2)| ≤ 28*t^4 := by
    rw [show 4/π^2*P^2*P₁*(1-6*s^2) = (4*P^2*P₁*(1-6*s^2))/π^2 by ring]
    apply bound_abs_div_pi _ 2
    convert bound_abs_mul (bound_abs_mul (bound_abs_mul (show |(4:ℝ)| ≤ 4 by norm_num) (hpPow 2)) hP₁) hS₁ using 1
    ring
  have hTerm₃ : |P*P₁^2/π*(2*s-4*s^3)| ≤ 6*t^4 := by
    rw [show P*P₁^2/π*(2*s-4*s^3) = (P*P₁^2*(2*s-4*s^3))/π^1 by ring]
    exact bound_abs_div_pi (by simpa using bound_abs_mul (bound_abs_mul hp hP₁sq) hS₂) 1
  have hTerm₄ : |2*P₁*P₂*s^2*(1-s^2)| ≤ 4*t^4 := by
    rw [show 2*P₁*P₂*s^2*(1-s^2) = 2*P₁*P₂*(s^2*(1-s^2)) by ring]
    convert bound_abs_mul (bound_abs_mul (bound_abs_mul (show |(2:ℝ)| ≤ 2 by norm_num) hP₁) hP₂) hS₃ using 1
    ring
  have hTerm₅ : |4/π*P*P₂*(s-2*s^3)| ≤ 12*t^4 := by
    rw [show 4/π*P*P₂*(s-2*s^3) = (4*P*P₂*(s-2*s^3))/π^1 by ring]
    apply bound_abs_div_pi _ 1
    convert bound_abs_mul (bound_abs_mul (bound_abs_mul (show |(4:ℝ)| ≤ 4 by norm_num) hp) hP₂) hS₄ using 1
    ring
  have hBracket : |nomeComplementBracket r s| ≤ 82*t^4 := by
    unfold nomeComplementBracket
    have h := bound_abs_sub (bound_abs_sub (bound_abs_sub (bound_abs_sub hTerm₁ hTerm₂) hTerm₃) hTerm₄) hTerm₅
    linarith only [h]
  have hGeom : |(1/4:ℝ)*P^3*Θ*s^2*(1-s^2)| ≤ 4*t^4 := by
    rw [show (1/4:ℝ)*P^3*Θ*s^2*(1-s^2) = (1/4)*P^3*Θ*(s^2*(1-s^2)) by ring]
    convert bound_abs_mul (bound_abs_mul (bound_abs_mul (show |(1/4:ℝ)| ≤ 1/4 by norm_num) (hpPow 3)) hΘ) hS₃ using 1
    ring
  have hXi₀ : |axisATwo u*axisXiZero u| ≤ 254*t^4 := by
    have hB := bound_abs_sub (bound_abs_mul (show |(3/2:ℝ)| ≤ 3/2 by norm_num) hBracket) hGeom
    have hEq : P^3*(axisATwo u*axisXiZero u) =
        (3/2)*nomeComplementBracket r s-(1/4)*P^3*Θ*s^2*(1-s^2) := by
      have h := axisXiZero_nome_formula hu
      dsimp [P,Θ,r,s]
      linear_combination h
    rw [← hEq,abs_mul,abs_of_nonneg (pow_nonneg hP₀ 3)] at hB
    have hpCube : (1/2:ℝ) ≤ P^3 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (19/20:ℝ)) hPlo 3
      change (19/20:ℝ)^3 ≤ P^3 at h
      norm_num at h
      linarith only [h]
    have h := mul_le_mul_of_nonneg_right hpCube (abs_nonneg (axisATwo u*axisXiZero u))
    linarith only [h,hB]
  have haU : axisATwo u ≤ 2 := by
    rw [(axis_nome_modes hu).2.2.2.2.2.1]
    have h := pow_le_pow_left₀ hP₀ hPhi 2
    linarith only [h]
  have hap : |deriv axisATwo u| ≤ 1 := by
    rw [(axisATwo_nome_derivative hu).1,abs_div,abs_of_nonneg hP₀]
    apply (div_le_one ((by norm_num : (0:ℝ) < 19/20).trans_le hPlo)).2
    change P₁ ≤ 32*r^2 at hP₁hi
    change r^2 < 1/96 at hy
    rw [abs_of_nonneg hP₁₀]
    linarith only [hPlo,hP₁hi,hy]
  have hR : |deriv axisR u| ≤ 8*t^4 := by
    have hA : |axisATwo u/2| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (axisA_pos hu).2.le (by norm_num))]
      linarith only [haU]
    have hS₅ : |s^2*(s^2-1)| ≤ 2*t^4 := by
      rw [show s^2*(s^2-1) = -(s^2*(1-s^2)) by ring,abs_neg]
      exact hS₃
    have hb₁ : |deriv axisATwo u*s^2*(s^2-1)| ≤ 2*t^4 := by
      rw [mul_assoc]
      simpa only [one_mul] using bound_abs_mul hap hS₅
    have hb₂ : |2*s*(2*s^2-1)/π| ≤ 6*t^4 := by
      rw [show 2*s*(2*s^2-1)/π = -(2*s-4*s^3)/π^1 by ring]
      apply bound_abs_div_pi _ 1
      simpa only [abs_neg] using hS₂
    have hbr : |deriv axisATwo u*s^2*(s^2-1)+2*s*(2*s^2-1)/π| ≤ 8*t^4 := by
      exact (abs_add_le _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))
    rw [← abs_neg (deriv axisR u),axisR_neg_derivative_formula hu]
    simpa only [one_mul] using bound_abs_mul hA hbr
  have hRpos : |max (deriv axisR u) 0| ≤ 8*t^4 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hR) (by positivity)
  have hProd : |axisATwo u*(2*max (deriv axisR u) 0)| ≤ 32*t^4 := by
    have ha : |axisATwo u| ≤ 2 := (abs_of_pos (axisA_pos hu).2).trans_le haU
    convert bound_abs_mul ha (bound_abs_mul (show |(2:ℝ)| ≤ 2 by norm_num) hRpos) using 1
    ring
  rw [axisXi_eq_zero_add,mul_add]
  exact (abs_add_le _ _).trans ((add_le_add hXi₀ hProd).trans (by linarith only [show 0 ≤ t^4 by positivity]))

end

end PersymmetricExtremals.Chains.SineContinuum
