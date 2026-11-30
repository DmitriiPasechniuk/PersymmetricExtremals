import Mathlib.NumberTheory.Modular
import PersymmetricExtremals.Chains.SineContinuum.CuspMellin

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open UpperHalfPlane hiding I
open scoped Real Modular MatrixGroups

noncomputable section

private theorem cuspG_half_sq_discriminant (z : ℍ) :
    cuspG ((z : ℂ) / 2) ^ 2 = ModularForm.discriminant z := by
  rw [cuspG, ModularForm.discriminant, ← pow_mul]
  congr 2
  ring

private theorem discriminant_scaled_invariant (z : ℍ) (γ : SL(2, ℤ)) :
    ‖ModularForm.discriminant (γ • z)‖ * (γ • z).im ^ 6 =
      ‖ModularForm.discriminant z‖ * z.im ^ 6 := by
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
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, div_pow, ← pow_mul]
  rw [div_eq_mul_inv, ← hn]
  ring

private theorem discriminant_scaled_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, ‖ModularForm.discriminant z‖ * z.im ^ 6 ≤ C := by
  obtain ⟨D, hD, hDecay⟩ := cuspG_uniform_decay
  let C : ℝ := D ^ 2 * ((6 : ℕ).factorial : ℝ) / (2 * π) ^ 6
  refine ⟨C, by positivity, fun z => ?_⟩
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul z
  rw [← discriminant_scaled_invariant z γ]
  let w : ℍ := γ • z
  change ‖ModularForm.discriminant w‖ * w.im ^ 6 ≤ C
  have him : ((w : ℂ) / 2).im = w.im / 2 := by simp
  have hDecay' := hDecay ((w : ℂ) / 2) (by rw [him]; change 1 / 2 ≤ w.im at hγ; linarith)
  rw [him, show -2 * π * (w.im / 2) = -π * w.im by ring] at hDecay'
  have hexp : w.im ^ 6 * Real.exp (-2 * π * w.im) ≤ ((6 : ℕ).factorial : ℝ) / (2 * π) ^ 6 := by
    have hpow := Real.pow_div_factorial_le_exp (2 * π * w.im)
      (show 0 ≤ 2 * π * w.im from by positivity) 6
    rw [mul_pow, div_le_iff₀ (by positivity)] at hpow
    rw [show -2 * π * w.im = -(2 * π * w.im) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith only [hpow]
  rw [← cuspG_half_sq_discriminant, norm_pow]
  calc
    _ ≤ (D * Real.exp (-π * w.im)) ^ 2 * w.im ^ 6 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hDecay' 2) (by positivity)
    _ = D ^ 2 * (w.im ^ 6 * Real.exp (-2 * π * w.im)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    _ ≤ C := by simpa [C, mul_div_assoc] using mul_le_mul_of_nonneg_left hexp (sq_nonneg D)

private theorem cuspEtaProduct_cauchy_bound {r B : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hB : ∀ q : ℂ, ‖q‖ = r → ‖cuspEtaProduct q‖ ≤ B) (k : ℕ) :
    ‖cuspCoefficient (2 * k + 1)‖ * r ^ k ≤ B := by
  have hdiff : DifferentiableOn ℂ cuspEtaProduct (Metric.closedBall (0 : ℂ) r) :=
    (ModularForm.differentiableOn_tprod_one_sub_pow.fun_pow 12).mono (Metric.closedBall_subset_ball hr₁)
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr k
  have hbound := circleIntegral.norm_integral_le_of_norm_le_const hr.le
    (C := B / r ^ (k + 1)) (f := fun q : ℂ => (1 / (q - 0) ^ (k + 1)) • cuspEtaProduct q)
    (c := 0) (fun q hq => by
      rw [Metric.mem_sphere, dist_zero_right] at hq
      rw [norm_smul, sub_zero, norm_div, norm_one, norm_pow, hq, one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hB q hq) (by positivity))
  rw [hcauchy] at hbound
  have hn : ‖(2 * (π : ℂ) * I / (k.factorial : ℂ)) • iteratedDeriv k cuspEtaProduct 0‖ =
      2 * π * ‖cuspCoefficient (2 * k + 1)‖ := by
    rw [cuspCoefficient_odd]
    simp only [norm_smul, norm_div, norm_mul, norm_I, mul_one, norm_inv, norm_ofNat,
      norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [hn, pow_succ] at hbound
  have h := (mul_le_mul_iff_right₀ Real.two_pi_pos).mp (by simpa [mul_assoc] using hbound)
  rw [show r * (B / (r ^ k * r)) = B / r ^ k by field_simp] at h
  exact (le_div_iff₀ (pow_pos hr _)).mp h

private theorem cuspEtaProduct_bound_on_circle :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : ℕ) (q : ℂ),
      ‖q‖ = Real.exp (-(1 / ((k : ℝ) + 1))) → ‖cuspEtaProduct q‖ ≤ B * ((k : ℝ) + 1) ^ 3 := by
  obtain ⟨C, hC, hDisc⟩ := discriminant_scaled_bounded
  let A : ℝ := C * (2 * π) ^ 6 * Real.exp 1
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, fun k q hq => ?_⟩
  let m : ℝ := (k : ℝ) + 1
  let r : ℝ := Real.exp (-(1 / m))
  have hm : 0 < m := by dsimp [m]; positivity
  have hm₁ : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hm))
  change ‖q‖ = r at hq
  have hq₀ : q ≠ 0 := norm_ne_zero_iff.mp (hq ▸ hr₀.ne')
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos (hq ▸ hr₁) hq₀⟩
  have him : z.im = 1 / (2 * π * m) := by
    change (Function.Periodic.invQParam 1 q).im = _
    rw [Function.Periodic.im_invQParam, hq]
    dsimp only [r]
    rw [Real.log_exp]
    ring_nf
  have hnome : cuspNome ((z : ℂ) / 2) ^ 2 = q := by
    calc
      _ = Function.Periodic.qParam 1 (z : ℂ) := by
        rw [cuspNome, ← Complex.exp_nat_mul, Function.Periodic.qParam]
        simp only [ofReal_one, div_one]
        congr 1
        push_cast
        ring
      _ = q := Function.Periodic.qParam_right_inv one_ne_zero hq₀
  have hdisc := hDisc z
  rw [← cuspG_half_sq_discriminant, cuspG_eq_nome, hnome, norm_pow, norm_mul, mul_pow,
    ← norm_pow, hnome, hq, him] at hdisc
  have hscaled : r * ‖cuspEtaProduct q‖ ^ 2 ≤ C * (2 * π * m) ^ 6 := by
    rw [one_div_pow, mul_one_div] at hdisc
    exact (div_le_iff₀ (by positivity)).mp hdisc
  have hrInv : r⁻¹ ≤ Real.exp 1 := by
    dsimp only [r]
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr (div_le_one_of_le₀ hm₁ hm.le)
  have hsq : ‖cuspEtaProduct q‖ ^ 2 ≤ A * m ^ 6 := by
    calc
      _ ≤ C * (2 * π * m) ^ 6 / r :=
        (le_div_iff₀ hr₀).mpr (by simpa only [mul_comm] using hscaled)
      _ ≤ C * (2 * π * m) ^ 6 * Real.exp 1 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hrInv (by positivity)
      _ = A * m ^ 6 := by unfold A; ring
  have hA : 0 ≤ A := by unfold A; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt A * m ^ 3)).mp
  rwa [mul_pow, Real.sq_sqrt hA, ← pow_mul]

/-- An elementary polynomial bound for the Fourier coefficients of η(2z)^12. -/
theorem cuspCoefficient_cube_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ‖cuspCoefficient n‖ ≤ C * (n : ℝ) ^ 3 := by
  obtain ⟨B, hB, hCircle⟩ := cuspEtaProduct_bound_on_circle
  refine ⟨B * Real.exp 1, by positivity, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega, cuspCoefficient_even, norm_zero]
    positivity
  · have hn' : n = 2 * k + 1 := by omega
    let m : ℝ := (k : ℝ) + 1
    let r : ℝ := Real.exp (-(1 / m))
    have hm : 0 < m := by dsimp [m]; positivity
    have hr : 0 < r := Real.exp_pos _
    have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hm))
    have hc := cuspEtaProduct_cauchy_bound hr hr₁ (hCircle k) k
    have hk_exp : (r ^ k)⁻¹ ≤ Real.exp 1 := by
      dsimp only [r]
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hk_le : (k : ℝ) ≤ m := by dsimp [m]; linarith
      rw [show -((k : ℝ) * -(1 / m)) = (k : ℝ) / m by ring]
      exact div_le_one_of_le₀ hk_le hm.le
    have hkm : m ≤ (n : ℝ) := by rw [hn']; push_cast; dsimp [m]; linarith
    rw [hn']
    calc
      _ ≤ B * m ^ 3 / r ^ k := (le_div_iff₀ (pow_pos hr _)).mpr hc
      _ ≤ B * m ^ 3 * Real.exp 1 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hk_exp (by positivity)
      _ = B * Real.exp 1 * m ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (hn' ▸ hkm) 3) (by positivity)

end
end PersymmetricExtremals.Chains.SineContinuum
