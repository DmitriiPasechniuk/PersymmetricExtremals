import PersymmetricExtremals.Chains.SineContinuum.CuspCoefficientBound
import PersymmetricExtremals.Chains.SineContinuum.CuspFastEstimates

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Finset Filter
open UpperHalfPlane hiding I
open scoped Real Modular MatrixGroups

noncomputable section

private theorem norm_cuspEtaProduct_le_two {q : ℂ} (hq : ‖q‖ ≤ 1/23) :
    ‖cuspEtaProduct q‖ ≤ 2 := by
  have hq₁ : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  have hp := (ModularForm.multipliable_one_sub_pow hq₁).hasProd
  have hlim := continuous_norm.continuousAt.tendsto.comp hp
  have h66 : ‖∏' k : ℕ, (1 - q^(k+1))‖ ≤ Real.exp (1/22) := by
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro s
    change ‖∏ k ∈ s, (1 - q^(k+1))‖ ≤ _
    calc
      _ = ∏ k ∈ s, ‖1 - q^(k+1)‖ := norm_prod ..
      _ ≤ ∏ k ∈ s, (1 + (1/23 : ℝ)^(k+1)) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by
          exact (norm_sub_le _ _).trans (by rw [norm_one, norm_pow]; gcongr)
      _ ≤ Real.exp (∑ k ∈ s, (1/23 : ℝ)^(k+1)) :=
        Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/23) (by norm_num)
        have hg' := (summable_nat_add_iff 1).2 hg
        have hsum := hg'.sum_le_tsum s (fun k _ => by positivity)
        have he := hg.tsum_eq_zero_add
        rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/23)
          (by norm_num : (1/23 : ℝ) < 1), pow_zero] at he
        linarith
  rw [cuspEtaProduct, norm_pow]
  calc
    _ ≤ Real.exp (1/22)^12 := pow_le_pow_left₀ (norm_nonneg _) h66 _
    _ = Real.exp (6/11) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    _ ≤ (2+6/11)/(2-6/11) := Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)
    _ ≤ 2 := by norm_num

private theorem cuspG_bound_reduced (z : ℂ) (hz : 1/4 ≤ z.im) :
    ‖cuspG z‖ ≤ 2 * Real.exp (-2*π*z.im) := by
  have hq : ‖cuspNome z ^ 2‖ ≤ 1/23 := by
    rw [norm_pow, cuspNome_norm, ← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr ?_).trans cuspExp_neg_pi_lt_one_div_twentyThree.le
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) Real.pi_pos.le]
  rw [cuspG_eq_nome, norm_mul, cuspNome_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_cuspEtaProduct_le_two hq) (by positivity)

private theorem exp_cubic_max (x : ℝ) (hx : 0 ≤ x) :
    x^3*Real.exp (-x) ≤ 27*Real.exp (-3) := by
  have h := Real.add_one_le_exp (x/3-1)
  have hbase : x/3 ≤ Real.exp (x/3-1) := by linarith
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ x/3) hbase 3
  rw [← Real.exp_nat_mul] at hc
  norm_num only [Nat.cast_ofNat] at hc
  rw [show (3:ℝ)*(x/3-1) = x + (-3) by ring, Real.exp_add] at hc
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  nlinarith only [hc]

private theorem cuspHalfSq_eq_discriminant (z : ℍ) :
    cuspG ((z : ℂ)/2)^2 = ModularForm.discriminant z := by
  rw [cuspG, ModularForm.discriminant, ← pow_mul]
  congr 2
  ring

private theorem disc_scaled_invariant (z : ℍ) (γ : SL(2, ℤ)) :
    ‖ModularForm.discriminant (γ • z)‖ * (γ • z).im^6 =
      ‖ModularForm.discriminant z‖ * z.im^6 := by
  have h := congrFun
    (SlashInvariantForm.slash_action_generators_SL2Z ModularForm.discriminant_S_invariant
      ModularForm.discriminant_T_invariant γ) z
  rw [ModularForm.SL_slash_apply] at h
  change ModularForm.discriminant (γ • z) * denom γ z ^ (-(12 : ℤ)) =
    ModularForm.discriminant z at h
  have hn := congrArg norm h
  rw [norm_mul, norm_zpow, zpow_neg] at hn
  change ‖ModularForm.discriminant (γ • z)‖ * (‖denom γ z‖ ^ (12 : ℕ))⁻¹ =
    ‖ModularForm.discriminant z‖ at hn
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, div_pow, ← pow_mul,
    div_eq_mul_inv, ← hn]
  ring

private theorem cuspG_scaled_sharp (z : ℍ) :
    ‖cuspG ((z : ℂ)/2)‖ * z.im^3 ≤ 2*(3/π)^3*Real.exp (-3) := by
  let D : ℝ := 2*(3/π)^3*Real.exp (-3)
  apply (sq_le_sq₀ (by positivity : 0 ≤ ‖cuspG ((z : ℂ)/2)‖ * z.im^3)
    (by positivity)).mp
  rw [mul_pow, ← norm_pow, cuspHalfSq_eq_discriminant, ← pow_mul]
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_one_half_le_im_smul z
  rw [← disc_scaled_invariant z γ]
  let w : ℍ := γ • z
  have hw : (1/2 : ℝ) ≤ w.im := hγ
  have hwim : ((w:ℂ)/2).im = w.im/2 := by simp
  have h₀ := cuspG_bound_reduced ((w:ℂ)/2) (by rw [hwim]; linarith)
  rw [hwim, show -2*π*(w.im/2) = -(π*w.im) by ring] at h₀
  have hnorm :=
    mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ w.im^3)
  have hD : 2*Real.exp (-(π*w.im))*w.im^3 ≤ D := by
    have hh := exp_cubic_max (π*w.im) (by positivity)
    rw [mul_pow] at hh
    calc
      _ = (2/π^3) * (π^3*w.im^3*Real.exp (-(π*w.im))) := by field_simp
      _ ≤ (2/π^3)*(27*Real.exp (-3)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = D := by unfold D; ring
  change ‖ModularForm.discriminant w‖ * w.im^6 ≤ D^2
  rw [← cuspHalfSq_eq_discriminant, norm_pow]
  rw [show w.im^6 = (w.im^3)^2 by ring, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hnorm.trans hD) 2

private theorem cuspEtaProduct_cauchy {r B : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hB : ∀ q : ℂ, ‖q‖ = r → ‖cuspEtaProduct q‖ ≤ B) (k : ℕ) :
    ‖cuspCoefficient (2*k+1)‖ * r^k ≤ B := by
  have hdiff : DifferentiableOn ℂ cuspEtaProduct (Metric.closedBall (0 : ℂ) r) :=
    (ModularForm.differentiableOn_tprod_one_sub_pow.fun_pow 12).mono (Metric.closedBall_subset_ball hr₁)
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr k
  have hbound := circleIntegral.norm_integral_le_of_norm_le_const hr.le
    (C := B / r^(k+1)) (f := fun q : ℂ => (1/(q-0)^(k+1)) • cuspEtaProduct q)
    (c := 0) (fun q hq => by
      rw [Metric.mem_sphere, dist_zero_right] at hq
      rw [norm_smul, sub_zero, norm_div, norm_one, norm_pow, hq, one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hB q hq) (by positivity))
  rw [hcauchy] at hbound
  have hn : ‖(2 * (π : ℂ) * I / (k.factorial : ℂ)) • iteratedDeriv k cuspEtaProduct 0‖ =
      2 * π * ‖cuspCoefficient (2*k+1)‖ := by
    rw [cuspCoefficient_odd]
    simp only [norm_smul, norm_div, norm_mul, norm_I, mul_one, norm_inv, norm_ofNat,
      norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [hn, pow_succ] at hbound
  have hh := (mul_le_mul_iff_right₀ Real.two_pi_pos).mp (by simpa [mul_assoc] using hbound)
  rw [show r * (B / (r^k*r)) = B/r^k by field_simp] at hh
  exact (le_div_iff₀ (pow_pos hr _)).mp hh

private theorem cuspEtaProduct_sharp_circle (k : ℕ) (q : ℂ)
    (hq : ‖q‖ = Real.exp (-(6/((2*k+1 : ℕ) : ℝ)))) :
    ‖cuspEtaProduct q‖ ≤ 2*((2*k+1 : ℕ) : ℝ)^3 *
      Real.exp (-(6*(k : ℝ)/((2*k+1 : ℕ) : ℝ))) := by
  let n : ℝ := (2*k+1 : ℕ)
  let r : ℝ := Real.exp (-(6/n))
  have hn : 0 < n := by unfold n; positivity
  change ‖q‖ = r at hq
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < 6/n))
  have hq₀ : q ≠ 0 := norm_ne_zero_iff.mp (hq ▸ hr.ne')
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos (hq ▸ hr₁) hq₀⟩
  have him : z.im = 3/(π*n) := by
    change (Function.Periodic.invQParam 1 q).im = _
    rw [Function.Periodic.im_invQParam, hq]
    dsimp only [r]
    rw [Real.log_exp]
    ring
  have hnome : cuspNome ((z:ℂ)/2)^2 = q := by
    calc
      _ = Function.Periodic.qParam 1 (z : ℂ) := by
        rw [cuspNome, ← Complex.exp_nat_mul, Function.Periodic.qParam]
        simp only [ofReal_one, div_one]
        congr 1
        push_cast
        ring
      _ = q := Function.Periodic.qParam_right_inv one_ne_zero hq₀
  have h := cuspG_scaled_sharp z
  have hqNorm : ‖cuspNome ((z:ℂ)/2)‖ = Real.exp (-(3/n)) := by
    rw [cuspNome_norm, show ((z:ℂ)/2).im = z.im/2 by simp, him]
    congr 1
    field_simp
  rw [cuspG_eq_nome, hnome, norm_mul, hqNorm, him] at h
  have hd : ‖cuspEtaProduct q‖ * Real.exp (-(3/n)) ≤ 2*n^3*Real.exp (-3) := by
    have he := (le_div_iff₀ (by positivity : 0 < (3/(π*n))^3)).2
      (by simpa only [mul_comm (Real.exp (-(3/n)))] using h)
    calc
      _ ≤ 2*(3/π)^3*Real.exp (-3)/(3/(π*n))^3 := he
      _ = _ := by field_simp
  have hh := (le_div_iff₀ (Real.exp_pos (-(3/n)))).2 hd
  rw [mul_div_assoc, ← Real.exp_sub, show (-3:ℝ) - -(3/n) = -(6*(k:ℝ)/n) by
    dsimp [n]; push_cast; field_simp; ring] at hh
  exact hh

/-- Elementary numerical bound for the Fourier coefficients. -/
theorem cuspCoefficient_le_two_cube (n : ℕ) :
    ‖cuspCoefficient n‖ ≤ 2*(n:ℝ)^3 := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show n = 2*k by omega, cuspCoefficient_even, norm_zero]
    positivity
  · rw [show n = 2*k+1 by omega]
    let m : ℝ := (2*k+1 : ℕ)
    let r : ℝ := Real.exp (-(6/m))
    have mpos : 0 < m := by dsimp only [m]; positivity
    have hr : 0 < r := Real.exp_pos _
    have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < 6/m))
    have h := cuspEtaProduct_cauchy hr hr₁ (cuspEtaProduct_sharp_circle k) k
    change ‖cuspCoefficient (2*k+1)‖ * r^k ≤ _ at h
    dsimp only [r] at h
    rw [← Real.exp_nat_mul] at h
    have harg : (k : ℝ) * -(6/m) = -(6*(k:ℝ)/m) := by ring
    change ‖cuspCoefficient (2*k+1)‖ * Real.exp ((k:ℝ)*-(6/m)) ≤
      2*m^3*Real.exp (-(6*(k:ℝ)/m)) at h
    rw [harg] at h
    exact (mul_le_mul_iff_of_pos_right (Real.exp_pos _)).mp h

end
end PersymmetricExtremals.Chains.SineContinuum
