import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import PersymmetricExtremals.Chains.SineContinuum.CuspThetaSplit
import PersymmetricExtremals.Chains.SineContinuum.CuspEllipticMoments

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set MeasureTheory
open scoped Real Topology Interval LSeries.notation

noncomputable section

private def cuspSignedMomentCore (r : ℝ) : ℂ :=
  2*(cuspThetaMomentCore 1 r:ℂ)-(cuspThetaMomentCore 0 r:ℂ)

private def cuspSignedCoefficient (n : ℕ) : ℂ :=
  -16*(sigmaFive n:ℂ)+1040*(dilatedSigmaFive 2 n:ℂ)-1024*(dilatedSigmaFive 4 n:ℂ)

private def cuspSignedMultiplier (s : ℂ) : ℂ := -16+1040*(2:ℂ)^(-s)-1024*(4:ℂ)^(-s)

private theorem cuspE6_real_nome (r : ℝ) :
    cuspNome (cuspImaginary (r/2)) = (Real.exp (-π*r):ℂ) := by
  rw [cuspNome,cuspImaginary,Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π:ℂ)*(r:ℂ))*I_sq

private theorem cuspSignedMoment_hasSum {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ => cuspSignedCoefficient n*(Real.exp (-π*(n:ℝ)*r):ℂ))
      (cuspSignedMomentCore r) := by
  let q := cuspNome (cuspImaginary (r/2))
  have hq : ‖q‖ < 1 := cuspNome_norm_lt_one (by simp; positivity)
  have hA (t : ℝ) (ht : 0 < t) :
      (cuspThetaE6Axis t:ℂ) = 1-504*cuspSigmaFiveSeries (cuspNome (cuspImaginary t)) := by
    rw [cuspThetaEisenstein_imaginary, cuspThetaEisenstein_qExpansion (by simpa)]
  have hN₂ : cuspNome (cuspImaginary r) = q^2 := by
    have h := cuspE6_real_nome (2*r)
    rw [show 2*r/2=r by ring] at h
    dsimp only [q]
    rw [h,cuspE6_real_nome, ← ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hN₄ : cuspNome (cuspImaginary (2*r)) = q^4 := by
    have h := cuspE6_real_nome (4*r)
    rw [show 4*r/2=2*r by ring] at h
    dsimp only [q]
    rw [h,cuspE6_real_nome, ← ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hEq :
      cuspSignedMomentCore r = -16*cuspSigmaFiveSeries q+
        1040*cuspSigmaFiveSeries (q^2)-1024*cuspSigmaFiveSeries (q^4) := by
    have h := congrArg (fun x : ℝ => (x:ℂ)) (cuspThetaE6Axis_signed_combination hr)
    push_cast at h
    rw [hA _ (by positivity),hA _ hr,hA _ (by positivity),hN₂,hN₄] at h
    unfold cuspSignedMomentCore cuspThetaMomentCore
    norm_num
    have hQ := congrArg (fun x : ℝ => (x:ℂ)) (theta_quartic hr)
    push_cast at hQ
    rw [hQ]
    change _ = _
    linear_combination -h
  rw [hEq]
  have h₁ := (cuspSigmaFiveSeries_hasSum hq).mul_left (-16)
  have h₂ := (cuspSigmaFiveSeries_dilate hq (by decide : 0<2)).mul_left 1040
  have h₄ := (cuspSigmaFiveSeries_dilate hq (by decide : 0<4)).mul_left 1024
  refine ((h₁.add h₂).sub h₄).congr_fun fun n => ?_
  have he : q^n = (Real.exp (-π*(n:ℝ)*r):ℂ) := by
    dsimp only [q]
    rw [cuspE6_real_nome, ← ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  simp only [← he,cuspSignedCoefficient]
  ring

private theorem cuspSigmaFive_Dirichlet {s : ℂ} (hs : 7 < s.re) :
    LSeriesHasSum (fun n : ℕ => (sigmaFive n:ℂ)) s
      (riemannZeta s*riemannZeta (s-5)) := by
  have hs₁ : 1 < s.re := by linarith
  have hs₂ : 1 < (s-5).re := by simp only [sub_re,re_ofNat]; linarith
  have hconv : (fun n : ℕ => (sigmaFive n:ℂ)) =
      (fun _ : ℕ => (1:ℂ)) ⍟ (fun n : ℕ => (n:ℂ)^5) := by
    ext n
    rw [LSeries.convolution_def]
    change _ = ∑ p ∈ n.divisorsAntidiagonal, (1:ℂ)*(p.2:ℂ)^5
    rw [Nat.sum_divisorsAntidiagonal (fun _ m : ℕ => (1:ℂ)*(m:ℂ)^5),
      sigmaFive,ArithmeticFunction.sigma_eq_sum_div,Nat.cast_sum]
    simp
  have h₁ : LSeriesHasSum (fun _ : ℕ => (1:ℂ)) s (riemannZeta s) := LSeriesHasSum_one hs₁
  have h₂ : LSeriesHasSum (fun n : ℕ => (n:ℂ)^5) s (riemannZeta (s-5)) := by
    refine (LSeriesHasSum_one hs₂).congr_fun fun n => ?_
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    simp only [LSeries.term_of_ne_zero hn.ne',Pi.one_apply]
    rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn.ne'),cpow_ofNat]
    have hA : (n:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
    field_simp [hA,Nat.cast_ne_zero.mpr hn.ne']
  rw [hconv]
  exact h₁.convolution h₂

private theorem cuspDilatedSigmaFive_Dirichlet {s : ℂ} (hs : 7 < s.re) {a : ℕ} (ha : 0<a) :
    LSeriesHasSum (fun n : ℕ => (dilatedSigmaFive a n:ℂ)) s
      ((a:ℂ)^(-s)*(riemannZeta s*riemannZeta (s-5))) := by
  let f (n : ℕ) := a*n
  have hinj : Function.Injective f := by
    intro n m h
    exact Nat.eq_of_mul_eq_mul_left ha h
  refine (hinj.hasSum_iff (fun n hn => ?_)).mp ?_
  · have hh : ¬a∣n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp [LSeries.term,dilatedSigmaFive,hh]
  · refine ((cuspSigmaFive_Dirichlet hs).mul_left ((a:ℂ)^(-s))).congr_fun fun n => ?_
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [f]
    have hn₀ : a*n ≠ 0 := Nat.mul_ne_zero ha.ne' hn.ne'
    simp only [Function.comp_apply,f,LSeries.term_of_ne_zero hn₀,LSeries.term_of_ne_zero hn.ne',
      dilatedSigmaFive,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ ha,Nat.cast_mul]
    have hd := Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (a:ℝ) by positivity)
      (show 0 ≤ (n:ℝ) by positivity) s
    simp only [ofReal_natCast] at hd
    rw [hd, cpow_neg, div_mul_eq_div_div_swap, div_eq_inv_mul]

private theorem cuspSignedCoefficient_dirichlet {s : ℂ} (hs : 7 < s.re) :
    LSeriesHasSum cuspSignedCoefficient s (cuspSignedMultiplier s*riemannZeta s*riemannZeta (s-5)) := by
  have h₁ := (cuspSigmaFive_Dirichlet hs).mul_left (-16)
  have h₂ := (cuspDilatedSigmaFive_Dirichlet hs (by decide : 0<2)).mul_left 1040
  have h₄ := (cuspDilatedSigmaFive_Dirichlet hs (by decide : 0<4)).mul_left 1024
  have hs := (h₁.add h₂).sub h₄
  unfold LSeriesHasSum
  convert hs using 1
  · funext n
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    simp only [LSeries.term_of_ne_zero hn.ne',cuspSignedCoefficient]
    ring
  · unfold cuspSignedMultiplier
    push_cast
    ring

private theorem cuspSignedCoefficient_norm (n : ℕ) :
    ‖cuspSignedCoefficient n‖ ≤ 2080*(n:ℝ)^6 := by
  have hs (k : ℕ) : (sigmaFive k:ℝ) ≤ (k:ℝ)^6 := by
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 5 k
  have hd (a : ℕ) : (dilatedSigmaFive a n:ℝ) ≤ (n:ℝ)^6 := by
    by_cases h : a ∣ n
    · rw [dilatedSigmaFive,ite_eq_left h]
      exact (hs _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.div_le_self n a) _)
    · simp [dilatedSigmaFive,h]
  unfold cuspSignedCoefficient
  calc
    _ ≤ ‖-16*(sigmaFive n:ℂ)‖+‖1040*(dilatedSigmaFive 2 n:ℂ)‖+
        ‖1024*(dilatedSigmaFive 4 n:ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 16*(n:ℝ)^6+1040*(n:ℝ)^6+1024*(n:ℝ)^6 := by
      simp only [norm_mul,norm_neg,norm_ofNat,norm_natCast]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hs n) (by norm_num))
        (mul_le_mul_of_nonneg_left (hd 2) (by norm_num)))
        (mul_le_mul_of_nonneg_left (hd 4) (by norm_num))
    _ = _ := by ring

private theorem cuspSignedMoment_mellin_right {s : ℂ} (hs : 7 < s.re) :
    mellin cuspSignedMomentCore s =
      (π:ℂ)^(-s)*Gamma s*cuspSignedMultiplier s*riemannZeta s*riemannZeta (s-5) := by
  have hsum : Summable (fun n : ℕ => ‖cuspSignedCoefficient n‖/(n:ℝ)^s.re) := by
    have hr : (6:ℝ)-s.re < -1 := by linarith
    refine ((Real.summable_nat_rpow.mpr hr).mul_left 2080).of_nonneg_of_le (fun _ => by positivity) ?_
    intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [cuspSignedCoefficient,sigmaFive,dilatedSigmaFive]
      positivity
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (2080*(n:ℝ)^6)/(n:ℝ)^s.re :=
        div_le_div_of_nonneg_right (cuspSignedCoefficient_norm n) (by positivity)
      _ = _ := by rw [Real.rpow_sub hn',show (n:ℝ)^(6:ℝ)=(n:ℝ)^(6:ℕ) by norm_num]; ring
  have hp (n : ℕ) : cuspSignedCoefficient n = 0 ∨ 0 < (n:ℝ) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · exact Or.inl (by simp [cuspSignedCoefficient,sigmaFive,dilatedSigmaFive])
    · exact Or.inr (by exact_mod_cast hn)
  have h := hasSum_mellin_pi_mul hp (by linarith : 0 < s.re)
    (fun r hr => cuspSignedMoment_hasSum hr) hsum
  refine h.unique ?_
  have hd := (cuspSignedCoefficient_dirichlet hs).mul_left ((π:ℂ)^(-s)*Gamma s)
  convert hd using 1
  · funext n
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [cuspSignedCoefficient,sigmaFive,dilatedSigmaFive]
    simp only [ofReal_natCast,LSeries.term_of_ne_zero hn.ne']
    ring
  · ring

private theorem cuspSignedMoment_mellin_affine (s : ℂ) :
    mellin cuspSignedMomentCore s =
      2*mellin (fun r => (cuspThetaMomentCore 1 r:ℂ)) s -
        mellin (fun r => (cuspThetaMomentCore 0 r:ℂ)) s := by
  have h₁ := hasMellin_const_smul ((cuspThetaMomentCore_mellin_data (a:=1) (by decide)).1 s) (2:ℂ)
  have h₀ := (cuspThetaMomentCore_mellin_data (a:=0) (by decide)).1 s
  have hg := hasMellin_sub h₁.1 h₀
  calc
    _ = mellin (fun r => (2:ℂ) • (cuspThetaMomentCore 1 r:ℂ) -
        (cuspThetaMomentCore 0 r:ℂ)) s := rfl
    _ = _ := by rw [hg.2,h₁.2,smul_eq_mul]

private theorem cuspSignedMoment_mellin_entire : Differentiable ℂ (mellin cuspSignedMomentCore) := by
  simp only [funext cuspSignedMoment_mellin_affine]
  exact ((cuspThetaMomentCore_mellin_data (a:=1) (by decide)).2.const_mul 2).sub
    (cuspThetaMomentCore_mellin_data (a:=0) (by decide)).2

private theorem cuspRiemannZeta_regularized {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*riemannZeta s := by
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]

private theorem cuspSignedMoment_mellin_two : mellin cuspSignedMomentCore 2 = 1/4 := by
  let P (s : ℂ) : ℂ := (s-1)*(s-6)
  let Z₀ := DirichletCharacter.LFunctionTrivChar₁ 1
  let f (s : ℂ) := P s*(mellin cuspSignedMomentCore s/Gamma s)
  let g (s : ℂ) := (π:ℂ)^(-s)*cuspSignedMultiplier s*Z₀ s*Z₀ (s-5)
  have hpow (a : ℂ) (ha : a ≠ 0) : Differentiable ℂ (fun s : ℂ => a^(-s)) :=
    differentiable_id.neg.const_cpow (Or.inl ha)
  have hmult : Differentiable ℂ cuspSignedMultiplier := by
    unfold cuspSignedMultiplier
    exact ((hpow 2 (by norm_num)).const_mul 1040 |>.const_add (-16)).sub
      ((hpow 4 (by norm_num)).const_mul 1024)
  have hf : Differentiable ℂ f := by
    unfold f
    simp only [div_eq_mul_inv]
    exact (show Differentiable ℂ P by unfold P; fun_prop).mul
      (cuspSignedMoment_mellin_entire.mul differentiable_one_div_Gamma)
  have hg : Differentiable ℂ g := by
    have hz : Differentiable ℂ Z₀ := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
    exact (((hpow π (ofReal_ne_zero.mpr Real.pi_ne_zero)).mul hmult).mul hz).mul
      (hz.comp (differentiable_id.sub_const 5))
  have heq (s : ℂ) (hs : 7 < s.re) : f s = g s := by
    have hs₁ : s ≠ 1 := by intro h; rw [h,one_re] at hs; linarith
    have hs₆ : s-5 ≠ 1 := by
      intro h
      have H := congrArg Complex.re h
      simp only [sub_re,re_ofNat,one_re] at H
      linarith
    have hΓ : Gamma s ≠ 0 := Gamma_ne_zero fun n h => by
      have H := congrArg Complex.re h
      simp only [neg_re,natCast_re] at H
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    dsimp only [f,g,P,Z₀]
    rw [cuspSignedMoment_mellin_right hs,cuspRiemannZeta_regularized hs₁,
      cuspRiemannZeta_regularized hs₆]
    field_simp [hΓ]
    ring
  have hall : f = g := by
    refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) (z₀:=(8:ℂ)) ?_
    have hn : {s : ℂ | 7 < s.re} ∈ 𝓝 (8:ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (8:ℂ) ∈ {s : ℂ | 7 < s.re})
    exact Filter.mem_of_superset hn heq
  have h₂ := congrFun hall 2
  dsimp only [f,g,P,Z₀] at h₂
  have hΓ : Gamma 2 = 1 := by simp
  have hζ : riemannZeta (-3) = 1/120 := by
    rw [show (-3:ℂ) = -(3:ℕ) by norm_num,riemannZeta_neg_nat_eq_bernoulli,
      show bernoulli (3+1) = -1/30 by decide +kernel]
    norm_num
  rw [hΓ,div_one,cuspRiemannZeta_regularized (by norm_num : (2:ℂ)≠1),
    cuspRiemannZeta_regularized (by norm_num : (2:ℂ)-5≠1),
    show (2:ℂ)-5 = -3 by norm_num,riemannZeta_two,hζ,cuspSignedMultiplier] at h₂
  simp only [cpow_neg,cpow_ofNat] at h₂
  have hk := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hk] at h₂
  linear_combination h₂ / (-184320)

theorem cuspEllipticMoment_signed :
    (∫ p in (0:ℝ)..1, (2*p-1)*ellipticParameterK p^3*ellipticParameterK (1-p)) = π^5/64 := by
  let F (a : ℕ) (p : ℝ) := p^a*ellipticParameterK p^3*ellipticParameterK (1-p)
  have hI (a : ℕ) (ha : a ≤ 1) : IntervalIntegrable (F a) volume 0 1 :=
    ellipticMoment_integrable_of_theta ha (thetaMoment_integrable ha)
  have hF : (fun p : ℝ => (2*p-1)*ellipticParameterK p^3*ellipticParameterK (1-p)) =
      fun p => 2*F 1 p-F 0 p := by
    funext p
    simp only [F,pow_zero,one_mul,pow_one]
    ring
  rw [hF,intervalIntegral.integral_sub ((hI 1 (by decide)).const_mul 2) (hI 0 (by decide)),
    intervalIntegral.integral_const_mul]
  change 2*(∫ p in (0:ℝ)..1, p^1*ellipticParameterK p^3*ellipticParameterK (1-p)) -
    (∫ p in (0:ℝ)..1, p^0*ellipticParameterK p^3*ellipticParameterK (1-p)) = _
  rw [ellipticMoment_eq_thetaIntegral (by decide : (1:ℕ)≤1),
    ellipticMoment_eq_thetaIntegral (by decide : (0:ℕ)≤1)]
  have hIntegral (a : ℕ) :
      mellin (fun r => (cuspThetaMomentCore a r:ℂ)) 2 =
        ((∫ r in Ioi (0:ℝ), thetaMomentAt a r : ℝ):ℂ) := by
    simp only [mellin, show (2:ℂ)-1=1 by norm_num,cpow_one]
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    simp only [smul_eq_mul,cuspThetaMomentCore,thetaMomentAt,ofReal_mul,ofReal_pow]
    ring
  have h := cuspSignedMoment_mellin_two
  rw [cuspSignedMoment_mellin_affine,hIntegral 1,hIntegral 0] at h
  have hreal := congrArg Complex.re h
  simp only [sub_re,Complex.mul_re,re_ofNat,im_ofNat,ofReal_re,ofReal_im,mul_zero,sub_zero] at hreal
  norm_num at hreal
  linear_combination (π^5/16)*hreal


end
end PersymmetricExtremals.Chains.SineContinuum
