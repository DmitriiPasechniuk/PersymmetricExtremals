import PersymmetricExtremals.Chains.SineContinuum.AxisKernelTailIntegrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem exp_229_lower : (97:ℝ) < exp (229/50) := by
  have h := sum_le_exp_of_nonneg (x := (29/50:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h₁ : (2718/1000:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  calc
    _ < (2718/1000:ℝ)^4 * (1+29/50+(29/50)^2/2+(29/50)^3/6) := by norm_num
    _ ≤ (exp 1)^4 * exp (29/50) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ 4) (by linarith) (by norm_num) (by positivity)
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; norm_num

/-- The two explicit nome cutoffs hold at the rational lower endpoint for t. -/
theorem axisTail_nome_range {t : ℝ} (ht : 229/100 ≤ t) :
    exp (-t) < 51/500 ∧ exp (-t)^2 < 1/96 := by
  have heg : (97:ℝ) < exp (2*t) := exp_229_lower.trans_le (exp_le_exp.mpr (by linarith))
  have hq : exp (-t)^2 < (97:ℝ)⁻¹ := by
    rw [← exp_nat_mul, show ((2:ℕ):ℝ)*(-t) = -(2*t) by norm_num, exp_neg]
    exact (inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr heg
  exact ⟨(sq_lt_sq₀ (exp_pos _).le (by norm_num)).mp (hq.trans (by norm_num)), hq.trans (by norm_num)⟩

theorem axisTail_t_exp_neg_two_strictAntiOn :
    StrictAntiOn (fun t : ℝ => t*exp (-2*t)) (Ici (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop)
  intro t ht
  rw [interior_Ici] at ht
  have h := (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul (-2:ℝ)).exp)
  change HasDerivAt (fun t : ℝ => t*exp (-2*t)) _ t at h
  have he : deriv (fun t : ℝ => t*exp (-2*t)) t = (1-2*t)*exp (-2*t) := by
    rw [h.deriv]
    simp only [id_eq, mul_one, one_mul]
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Ioi.mp ht]) (exp_pos _)

private theorem t_exp_neg_two_bound {t : ℝ} (ht : 229/100 ≤ t) :
    640/19*t*exp (-2*t) < 1 := by
  have h₀ : (229/100:ℝ) * exp (-(229/50)) ≤ (229/100:ℝ) * (97:ℝ)⁻¹ := by
    rw [exp_neg]
    exact mul_le_mul_of_nonneg_left
      ((inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr exp_229_lower).le (by norm_num)
  have h := axisTail_t_exp_neg_two_strictAntiOn.antitoneOn
    (show (229/100:ℝ) ∈ Ici (1/2) by norm_num) (show t ∈ Ici (1/2) from by
      exact (by norm_num : (1/2:ℝ) ≤ 229/100).trans ht) ht
  change t*exp (-2*t) ≤ (229/100:ℝ)*exp (-2*(229/100)) at h
  rw [show (-2:ℝ)*(229/100) = -(229/50) by norm_num] at h
  calc
    _ = (640/19:ℝ)*(t*exp (-2*t)) := by ring
    _ ≤ (640/19:ℝ)*((229/100:ℝ)*(97:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (h.trans h₀) (by norm_num)
    _ < _ := by norm_num

theorem axisTail_nome_factors {t : ℝ} (ht : 229/100 ≤ t)
    (hpi₀ : (1-2*exp (-t)^2)^2 ≤ nomePi (exp (-t)))
    (hpi₁ : 19/20 ≤ nomePi (exp (-t)))
    (hp' : nomePiOne (exp (-t)) ≤ 32*exp (-t)^2)
    (hσ : sigma₁ (exp (-t)) ≤ (1-exp (-t)^2)⁻¹) :
    let r := exp (-t)
    let y := r^2
    sigma₁ r^28 / nomePi r^10 ≤ (1-y)⁻¹^28 * (1-2*y)⁻¹^20 ∧
    (1-y)⁻¹^28 * (1-2*y)⁻¹^20 < 5/2 ∧
    (nomePiOne r/nomePi r)*t ≤ 640/19*t*exp (-2*t) ∧
    640/19*t*exp (-2*t) < 1 := by
  let r := exp (-t)
  let y := r^2
  have hy : y < 1/96 := (axisTail_nome_range ht).2
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := (axisTail_nome_range ht).1.trans (by norm_num)
  have ht₀ : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 229/100).trans ht
  have hf : 0 ≤ sigma₁ r := (zero_le_one.trans (sigma₁_lower hr.le hr'))
  have hPi : 0 < nomePi r := (by norm_num : (0:ℝ) < 19/20).trans_le hpi₁
  have h₁ : 0 < 1-y := by linarith
  have h₂ : 0 < 1-2*y := by linarith
  have hb₁ : (1-y)⁻¹ ≤ (95/96:ℝ)⁻¹ := (inv_le_inv₀ h₁ (by norm_num)).mpr (by linarith)
  have hb₂ : (1-2*y)⁻¹ ≤ (47/48:ℝ)⁻¹ := (inv_le_inv₀ h₂ (by norm_num)).mpr (by linarith)
  change sigma₁ r^28 / nomePi r^10 ≤ (1-y)⁻¹^28 * (1-2*y)⁻¹^20 ∧
    (1-y)⁻¹^28 * (1-2*y)⁻¹^20 < 5/2 ∧
    (nomePiOne r/nomePi r)*t ≤ 640/19*t*exp (-2*t) ∧
    640/19*t*exp (-2*t) < 1
  refine ⟨?_, ?_, ?_, t_exp_neg_two_bound ht⟩
  · calc
      _ ≤ (1-y)⁻¹^28 / nomePi r^10 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hf hσ 28) (pow_nonneg hPi.le 10)
      _ ≤ (1-y)⁻¹^28 / ((1-2*y)^2)^10 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (sq_nonneg _) hpi₀ 10)
      _ = _ := by simp only [← pow_mul, div_eq_mul_inv, inv_pow, Nat.reduceMul]
  · exact (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr h₁.le) hb₁ 28)
      (pow_le_pow_left₀ (inv_nonneg.mpr h₂.le) hb₂ 20) (by positivity) (by positivity)).trans_lt (by norm_num)
  · have he : r^2 = exp (-2*t) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    calc
      _ ≤ (32*y/(19/20))*t := mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right hp' hPi.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi₁)) ht₀
      _ = _ := by dsimp [y]; rw [he]; ring

theorem axisTail_prefactor_lt :
    (16:ℝ)^7*(5/2)*5 < 900*1225*32*π^4 := by
  have hp : (3.14:ℝ)^4 < π^4 := pow_lt_pow_left₀ pi_gt_d2 (by norm_num) (by decide)
  norm_num at hp ⊢
  linarith

private theorem axisTailPrefactor_lt :
    (16^7/(1225*32*π^4) : ℝ) * (5/2) * 5 < 900 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 1225*32*π^4)).mpr
  linear_combination axisTail_prefactor_lt

theorem axisKernelTailEnvelope_bounds {t : ℝ} (ht : 229/100 ≤ t)
    (hpi₀ : (1-2*exp (-t)^2)^2 ≤ nomePi (exp (-t)))
    (hpi₁ : 19/20 ≤ nomePi (exp (-t)))
    (hp : 0 ≤ nomePiOne (exp (-t))) (hp' : nomePiOne (exp (-t)) ≤ 32*exp (-t)^2)
    (hσ : sigma₁ (exp (-t)) ≤ (1-exp (-t)^2)⁻¹) :
    0 ≤ axisKernelTailEnvelope t ∧ axisKernelTailEnvelope t ≤ 900*(t^3 * exp (-7*t)) := by
  let r := exp (-t)
  have ht₀ : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 229/100).trans ht
  have hPi : 0 < nomePi r := (by norm_num : (0:ℝ) < 19/20).trans_le hpi₁
  have hratio : 0 ≤ nomePiOne r / nomePi r := div_nonneg hp hPi.le
  have hnonneg : 0 ≤ sigma₁ r^28 / nomePi r^10 := by positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := axisTail_nome_factors ht hpi₀ hpi₁ hp' hσ
  refine ⟨by unfold axisKernelTailEnvelope; exact by positivity, ?_⟩
  have hA : sigma₁ r^28 / nomePi r^10 ≤ 5/2 := (h₁.trans_lt h₂).le
  have hB : (nomePiOne r / nomePi r)*t+4 ≤ 5 := by
    linarith [(h₃.trans_lt h₄).le]
  have hBN : 0 ≤ (nomePiOne r / nomePi r)*t+4 := by positivity
  let C : ℝ := 16^7/(1225*32*π^4)
  calc
    _ = (C*(sigma₁ r^28/nomePi r^10)*((nomePiOne r/nomePi r)*t+4))*(t^3*exp (-7*t)) := by
      unfold axisKernelTailEnvelope C r
      ring
    _ ≤ (C*(5/2)*5)*(t^3*exp (-7*t)) := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hA (by dsimp [C]; positivity)) hB hBN
        (by dsimp [C]; positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right axisTailPrefactor_lt.le (by positivity)

theorem axisKernelTailEnvelope_measurable : Measurable axisKernelTailEnvelope := by
  have hσ : Measurable sigma₁ :=
    Measurable.tsum fun j => measurable_id.pow_const (j*(j+1))
  have h₃ : Measurable thetaThree :=
    Measurable.tsum fun j : ℤ => by unfold gaussianThetaTerm; fun_prop
  have h₄ : Measurable thetaFour :=
    Measurable.tsum fun j : ℤ => by unfold thetaFourTerm gaussianThetaTerm; fun_prop
  have hArg : Measurable (fun r : ℝ => -log r/π) := measurable_log.neg.div_const _
  have hPi : Measurable nomePi := (h₃.comp hArg).mul (h₄.comp hArg)
  have hdPi : Measurable nomePiOne :=
    measurable_const.mul (measurable_id.mul (measurable_deriv nomePi))
  unfold axisKernelTailEnvelope
  fun_prop

theorem axisTail_cube_bound {t : ℝ} (ht : 2 ≤ t) :
    t^3 ≤ 8*exp (3*(t-2)/2) := by
  have hb : t ≤ 2*exp ((t-2)/2) := by linarith [add_one_le_exp ((t-2)/2)]
  calc
    _ ≤ (2*exp ((t-2)/2))^3 := pow_le_pow_left₀ (by linarith) hb 3
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul]
      norm_num
      rw [show 3*((t-2)/2) = 3*(t-2)/2 by ring]

theorem axisTail_kernel_majorant_integral :
    IntegrableOn (fun t : ℝ => t^3*exp (-7*t)) (Ioi 2) ∧
    900*(∫ t in Ioi (2:ℝ), t^3*exp (-7*t)) ≤ (14400/11)*exp (-14) ∧
    (14400/11)*exp (-14) < (1/500:ℝ) := by
  let f := fun t : ℝ => t^3*exp (-7*t)
  let g := fun t : ℝ => 8*exp (-3)*exp (-(11/2:ℝ)*t)
  have hg : IntegrableOn g (Ioi 2) :=
    (integrableOn_exp_mul_Ioi (a := -(11/2:ℝ)) (by norm_num) 2).const_mul _
  have hle (t : ℝ) (ht : 2 ≤ t) : f t ≤ g t := by
    have he : 8*exp (3*(t-2)/2)*exp (-7*t) = g t := by
      calc
        _ = 8*exp (3*(t-2)/2+(-7*t)) := by rw [mul_assoc, ← exp_add]
        _ = 8*exp (-3+(-(11/2:ℝ)*t)) := by
          rw [show 3*(t-2)/2+(-7*t) = -3+(-(11/2:ℝ)*t) by ring]
        _ = _ := by unfold g; rw [exp_add]; ring
    exact (mul_le_mul_of_nonneg_right (axisTail_cube_bound ht) (exp_pos _).le).trans_eq he
  have hfa : f ≤ᵐ[volume.restrict (Ioi (2:ℝ))] g :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => hle t ht.le)
  have hfN : 0 ≤ᵐ[volume.restrict (Ioi (2:ℝ))] f :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 2 < t) => by
      have ht₀ : 0 ≤ t := zero_le_two.trans ht.le
      dsimp [f]
      positivity)
  have hf : IntegrableOn f (Ioi 2) :=
    hg.mono_nonneg ((by unfold f; fun_prop : Measurable f).aestronglyMeasurable) hfN hfa
  refine ⟨hf, ?_, ?_⟩
  · have hA := integral_mono_ae hf hg hfa
    calc
      _ ≤ 900*(∫ t in Ioi (2:ℝ), g t) := mul_le_mul_of_nonneg_left hA (by norm_num)
      _ = _ := by
        unfold g
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
        norm_num
        rw [show (-14:ℝ) = -3+(-11) by norm_num, exp_add]
        ring
  · have he : (27/10:ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have hpow := pow_lt_pow_left₀ he (by norm_num) (n := 14) (by decide)
    rw [← exp_nat_mul] at hpow
    rw [show ((14:ℕ):ℝ)*1 = 14 by norm_num] at hpow
    have hE : (14400/11:ℝ)*500 < exp (14:ℝ) := (by norm_num : _ < (27/10:ℝ)^14).trans hpow
    rw [exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (exp_pos _)).mpr
    linarith

end

end PersymmetricExtremals.Chains.SineContinuum
