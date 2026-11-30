import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Uniform estimates for the Heine integral in §6.4. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set

theorem legendreHeine_radicand_bounds {u s : ℝ} (hu : 0 < u) (hs : u ≤ s) :
    2*sinh u*(s-u) ≤ 2*cosh s-2*cosh u ∧ s^2-u^2 ≤ 2*cosh s-2*cosh u := by
  let a := (s+u)/2
  let b := (s-u)/2
  have ha : u ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hA : 0 ≤ sinh a := sinh_nonneg_iff.mpr (hu.le.trans ha)
  have he : 2*cosh s-2*cosh u = 4*sinh a*sinh b := by
    have hs' : s=a+b := by dsimp [a,b]; ring
    have hu' : u=a-b := by dsimp [a,b]; ring
    rw [hs',hu',cosh_add,cosh_sub]
    ring
  have h₁ := mul_le_mul (sinh_strictMono.monotone ha) (self_le_sinh_iff.mpr hb) hb hA
  have h₂ := mul_le_mul (self_le_sinh_iff.mpr (hu.le.trans ha)) (self_le_sinh_iff.mpr hb) hb hA
  constructor <;> rw [he]
  · dsimp only [b] at h₁
    nlinarith only [h₁]
  · dsimp only [a,b] at h₂
    nlinarith only [h₂]

private theorem heineGaussian_integral {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t => exp (-(v*t))/sqrt t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), exp (-(v*t))/sqrt t) = sqrt (π/v) := by
  let f (t : ℝ) := exp (-t)/sqrt t
  have hPower (t : ℝ) (ht : 0 < t) : t^((1/2:ℝ)-1) = (sqrt t)⁻¹ := by
    rw [show (1/2:ℝ)-1= -(1/2) by norm_num,rpow_neg ht.le,← sqrt_eq_rpow]
  have hBase : IntegrableOn f (Ioi 0) :=
    (GammaIntegral_convergent (show (0:ℝ)<1/2 by norm_num)).congr_fun
      (fun t ht => by
        change exp (-t)*t^((1/2:ℝ)-1) = exp (-t)/sqrt t
        rw [hPower t ht,div_eq_mul_inv]) measurableSet_Ioi
  have hScaled := (integrableOn_Ioi_comp_mul_left_iff f (0:ℝ) hv).mpr
    (by simpa only [mul_zero] using hBase)
  have hSmul : IntegrableOn (fun t => sqrt v*f (v*t)) (Ioi 0) := hScaled.const_mul _
  constructor
  · apply hSmul.congr_fun _ measurableSet_Ioi
    intro t ht
    change sqrt v*(exp (-(v*t))/sqrt (v*t)) = exp (-(v*t))/sqrt t
    rw [sqrt_mul hv.le]
    field_simp [(sqrt_pos.mpr hv).ne',(sqrt_pos.mpr ht).ne']
  · calc
      _ = ∫ t in Ioi (0:ℝ), t^((1/2:ℝ)-1)*exp (-(v*t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change exp (-(v*t))/sqrt t = t^((1/2:ℝ)-1)*exp (-(v*t))
        rw [hPower t ht]
        ring
      _ = (1/v)^(1/2:ℝ)*Gamma (1/2) :=
        integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<1/2 by norm_num) hv
      _ = _ := by
        rw [Gamma_one_half_eq,← sqrt_eq_rpow,← sqrt_mul (by positivity : (0:ℝ) ≤ 1/v)]
        congr 1
        ring

theorem realLegendreQ_heine_gaussian_bound (n : ℕ) {u : ℝ} (hu : 0 < u) :
    let ν := (n:ℝ)+1/2
    realLegendreQ n (cosh u) ≤ exp (-ν*u)*sqrt (π/(2*ν*sinh u)) := by
  let ν := (n:ℝ)+1/2
  let f (s : ℝ) := exp (-ν*s)*legendreHeineKernel u s
  let g (t : ℝ) := exp (-(ν*t))/sqrt t
  let c := exp (-ν*u)/sqrt (2*sinh u)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hS := sinh_pos_iff.mpr hu
  have hS₂ : 0 < 2*sinh u := mul_pos two_pos hS
  obtain ⟨hf,hQ⟩ : IntegrableOn f (Ioi u) ∧ realLegendreQ n (cosh u) = ∫ s in Ioi u, f s :=
    realLegendreQ_heine n hu
  obtain ⟨hg,hG⟩ : IntegrableOn g (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), g t) = sqrt (π/ν) :=
    heineGaussian_integral hν
  have hImage : (fun t : ℝ => u+t) '' Ioi 0 = Ioi u := by rw [image_const_add_Ioi,add_zero]
  have hDeriv (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivWithinAt (fun x : ℝ => u+x) 1 (Ioi 0) t :=
    ((hasDerivAt_id t).const_add u).hasDerivWithinAt
  have hInj : InjOn (fun t : ℝ => u+t) (Ioi 0) := fun _ _ _ _ h => add_left_cancel h
  have hChange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj f
  have hInt := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hDeriv hInj f
  rw [hImage] at hChange hInt
  simp only [abs_one,one_smul] at hChange hInt
  have hPoint (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : f (u+t) ≤ c*g t := by
    have hLower : 2*sinh u*t ≤ 2*cosh (u+t)-2*cosh u := by
      convert (legendreHeine_radicand_bounds hu (le_add_of_nonneg_right ht.le)).1 using 1
      ring
    have hd := sqrt_pos.mpr (mul_pos hS₂ ht)
    calc
      f (u+t) = exp (-ν*(u+t))/sqrt (2*cosh (u+t)-2*cosh u) := by
        simp only [f,legendreHeineKernel,div_eq_mul_inv]
      _ ≤ exp (-ν*(u+t))/sqrt (2*sinh u*t) :=
        div_le_div_of_nonneg_left (exp_nonneg _) hd (sqrt_le_sqrt hLower)
      _ = c*g t := by
        rw [show -ν*(u+t)=(-ν*u)+(-(ν*t)) by ring,exp_add,sqrt_mul hS₂.le]
        simp only [c,g,div_eq_mul_inv,mul_inv_rev]
        ring
  change realLegendreQ n (cosh u) ≤ exp (-ν*u)*sqrt (π/(2*ν*sinh u))
  calc
    realLegendreQ n (cosh u) = ∫ t in Ioi (0:ℝ), f (u+t) := hQ.trans hChange
    _ ≤ ∫ t in Ioi (0:ℝ), c*g t := setIntegral_mono_on (hInt.mp hf) (hg.const_mul c) measurableSet_Ioi hPoint
    _ = exp (-ν*u)*(sqrt (π/ν)/sqrt (2*sinh u)) := by
      rw [integral_const_mul,hG]
      dsimp [c]
      ring
    _ = _ := by
      rw [← sqrt_div (by positivity : 0 ≤ π/ν)]
      congr 2
      field_simp [hν.ne',hS.ne']

end

end PersymmetricExtremals.Chains.SineContinuum
