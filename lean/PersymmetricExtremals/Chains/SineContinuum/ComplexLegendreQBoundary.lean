import PersymmetricExtremals.Chains.SineContinuum.ComplexLegendreQ
import PersymmetricExtremals.Chains.SineContinuum.LegendreSymmetry
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Analyticity, reflection and the boundary values of the complex Neumann integral. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Polynomial Complex Set MeasureTheory Filter
open scoped Interval Topology

private theorem complexLegendre_continuous (n : ℕ) : Continuous (complexLegendre n) :=
  ((legendrePolynomial n).map Complex.ofRealHom).continuous

theorem complexLegendreQ_differentiableOn (n : ℕ) :
    DifferentiableOn ℂ (complexLegendreQ n) legendreCutDomain := by
  intro z hz
  have hz1 : z-1 ≠ 0 :=
    sub_ne_zero.mpr (legendreCut_ne_ofReal hz (t := 1) (by norm_num))
  have hRat : DifferentiableAt ℂ (fun w : ℂ => (w+1)/(w-1)) z :=
    (differentiableAt_id.add_const _).div (differentiableAt_id.sub_const _) hz1
  have hLog : DifferentiableAt ℂ (fun w : ℂ => Complex.log ((w+1)/(w-1))) z := by
    change DifferentiableAt ℂ (Complex.log ∘ fun w : ℂ => (w+1)/(w-1)) z
    exact (Complex.hasDerivAt_log (complexLegendreRatio_inSlit hz)).differentiableAt.comp z hRat
  have hP : DifferentiableAt ℂ (complexLegendre n) z := by
    unfold complexLegendre
    fun_prop
  have hW : DifferentiableAt ℂ (fun w => ((legendreLogRemainder n).map Complex.ofRealHom).eval w) z := by
    fun_prop
  have he : complexLegendreQ n =ᶠ[𝓝 z]
      (fun w => (1/2:ℂ)*complexLegendre n w*Complex.log ((w+1)/(w-1)) -
        ((legendreLogRemainder n).map Complex.ofRealHom).eval w) := by
    have hm : ∀ᶠ w in 𝓝 z, w ∈ legendreCutDomain := legendreCutDomain_isOpen.mem_nhds hz
    exact hm.mono (fun _ hw => complexLegendreQ_logarithm n hw)
  exact ((((differentiableAt_const _).mul hP).mul hLog).sub hW).congr_of_eventuallyEq he
    |>.differentiableWithinAt

theorem complexLegendreQ_analytic (n : ℕ) :
    AnalyticOnNhd ℂ (complexLegendreQ n) legendreCutDomain :=
  (complexLegendreQ_differentiableOn n).analyticOnNhd legendreCutDomain_isOpen

theorem complexLegendreQ_reflection (n : ℕ) (z : ℂ) :
    complexLegendreQ n (-z) = (-1:ℂ)^(n+1)*complexLegendreQ n z := by
  let f (t : ℝ) : ℂ := complexLegendre n t/(-z-(t:ℂ))
  have hsubst := intervalIntegral.integral_comp_neg (f := f) (a := (-1:ℝ)) (b := 1)
  simp only [neg_neg] at hsubst
  have he (t : ℝ) : f (-t) = (-1:ℂ)^(n+1)*(complexLegendre n t/(z-(t:ℂ))) := by
    unfold f
    have hPr : complexLegendre n ((-t:ℝ):ℂ) = (-1:ℂ)^n*complexLegendre n (t:ℂ) := by
      rw [complexLegendre_ofReal, complexLegendre_ofReal, legendre_neg]
      push_cast
      norm_num
    rw [hPr, Complex.ofReal_neg, show -z-(-(t:ℂ)) = -(z-(t:ℂ)) by ring, div_neg]
    simp only [pow_succ, mul_neg_one, neg_mul, mul_div_assoc]
  calc
    complexLegendreQ n (-z) = (1/2:ℂ)*∫ t in (-1:ℝ)..1, f (-t) := by
      rw [hsubst]
      rfl
    _ = (-1:ℂ)^(n+1)*complexLegendreQ n z := by
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul, complexLegendreQ]
      ring

/-- The real Ferrers function on the interval of the cut. -/
def ferrersLegendreQ (n : ℕ) (x : ℝ) : ℝ :=
  (1/2)*legendre n x*Real.log ((1+x)/(1-x)) - (legendreLogRemainder n).eval x

private def upperHalf : Set ℂ := {z : ℂ | 0 < z.im}

private def lowerHalf : Set ℂ := {z : ℂ | z.im < 0}

/-- Imaginary part of the logarithmic argument in the Neumann formula. -/
theorem complexLegendreRatio_im (z : ℂ) :
    ((z+1)/(z-1)).im = -2*z.im/Complex.normSq (z-1) := by
  rw [Complex.div_im]
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, add_zero, sub_zero]
  ring

private theorem logRatio_continuousAt (x : ℝ) (hx : x < 1) :
    ContinuousAt (fun z : ℂ => (z+1)/(z-1)) (x:ℂ) :=
  (continuous_id.add continuous_const).continuousAt.div
    (continuous_id.sub continuous_const).continuousAt
    (sub_ne_zero.mpr (by exact_mod_cast hx.ne))

private theorem cutRatio_value (x : ℝ) :
    ((x:ℂ)+1)/((x:ℂ)-1) = Complex.ofReal ((x+1)/(x-1)) := by push_cast; rfl

private theorem cutRatio_norm {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ‖((x:ℂ)+1)/((x:ℂ)-1)‖ = (1+x)/(1-x) := by
  have hp : 0 < x+1 := by linarith [hx.1]
  have hm : x-1 < 0 := by linarith [hx.2]
  rw [cutRatio_value, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (div_neg_of_pos_of_neg hp hm),
    show x-1 = -(1-x) by ring, div_neg, neg_neg, add_comm]

private theorem cutRatio_re_neg {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (((x:ℂ)+1)/((x:ℂ)-1)).re < 0 := by
  rw [cutRatio_value, Complex.ofReal_re]
  exact div_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])

theorem legendreLogRemainder_ofReal (n : ℕ) (x : ℝ) :
    ((legendreLogRemainder n).map Complex.ofRealHom).eval (x:ℂ) =
      Complex.ofReal ((legendreLogRemainder n).eval x) := by
  rw [eval_map]
  exact Polynomial.eval₂_at_apply (p := legendreLogRemainder n) Complex.ofRealHom x

private theorem upperHalf_in_cutDomain {z : ℂ} (hz : z ∈ upperHalf) :
    z ∈ legendreCutDomain := by
  rintro ⟨t,_,rfl⟩
  exact (show 0 < (t:ℂ).im from hz).false

private theorem lowerHalf_in_cutDomain {z : ℂ} (hz : z ∈ lowerHalf) :
    z ∈ legendreCutDomain := by
  rintro ⟨t,_,rfl⟩
  exact (show (t:ℂ).im < 0 from hz).false

private theorem neumann_tendsto_of_log (n : ℕ) (s : Set ℂ) (hs : s ⊆ legendreCutDomain)
    {x : ℝ} {c : ℂ}
    (hc : Tendsto (fun z : ℂ => Complex.log ((z+1)/(z-1))) (𝓝[s] (x:ℂ)) (𝓝 c)) :
    Tendsto (complexLegendreQ n) (𝓝[s] (x:ℂ))
      (𝓝 ((1/2:ℂ)*complexLegendre n x*c - ((legendreLogRemainder n).map Complex.ofRealHom).eval (x:ℂ))) := by
  have hP := (complexLegendre_continuous n).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := s) (a := (x:ℂ)))
  have hW := ((legendreLogRemainder n).map Complex.ofRealHom).continuous.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := s) (a := (x:ℂ)))
  have h := ((((tendsto_const_nhds (x := (1/2:ℂ))).mul hP).mul hc).sub hW)
  refine h.congr' ?_
  have hS : ∀ᶠ z in 𝓝[s] (x:ℂ), z ∈ s := self_mem_nhdsWithin
  exact hS.mono (fun z hz => (complexLegendreQ_logarithm n (hs hz)).symm)

/-- Upper boundary values with the negative imaginary part in the Neumann normalization. -/
theorem complexLegendreQ_upper_boundary (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (complexLegendreQ n) (𝓝[{ z : ℂ | 0 < z.im }] (x:ℂ))
      (𝓝 ((ferrersLegendreQ n x:ℂ) - (Real.pi/2:ℝ)*I*(legendre n x:ℂ))) := by
  let a : ℂ := ((x:ℂ)+1)/((x:ℂ)-1)
  have hMap : Tendsto (fun z : ℂ => (z+1)/(z-1)) (𝓝[upperHalf] (x:ℂ)) (𝓝[lowerHalf] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(logRatio_continuousAt x hx.2).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change ((z+1)/(z-1)).im < 0
    rw [complexLegendreRatio_im]
    have hz1 : z-1 ≠ 0 := sub_ne_zero.mpr
      (legendreCut_ne_ofReal (upperHalf_in_cutDomain hz) (t:=1) (by norm_num))
    exact div_neg_of_neg_of_pos (by linarith [show 0 < z.im from hz]) (normSq_pos.mpr hz1)
  have hai : a.im = 0 := by dsimp [a]; rw [cutRatio_value, Complex.ofReal_im]
  have hLog := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (cutRatio_re_neg hx) hai).comp hMap
  have h := neumann_tendsto_of_log n upperHalf (fun _ => upperHalf_in_cutDomain) hLog
  have he :
      (1/2:ℂ)*complexLegendre n (x:ℂ)*(↑(Real.log ‖a‖) - (Real.pi:ℂ)*I) -
        ((legendreLogRemainder n).map Complex.ofRealHom).eval (x:ℂ) =
        (ferrersLegendreQ n x:ℂ) - (Real.pi/2:ℝ)*I*(legendre n x:ℂ) := by
    rw [complexLegendre_ofReal, legendreLogRemainder_ofReal, ferrersLegendreQ,
      show ‖a‖ = (1+x)/(1-x) from cutRatio_norm hx]
    push_cast
    ring
  rw [he] at h
  exact h

/-- Lower boundary values with the positive imaginary part in the Neumann normalization. -/
theorem complexLegendreQ_lower_boundary (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (complexLegendreQ n) (𝓝[{ z : ℂ | z.im < 0 }] (x:ℂ))
      (𝓝 ((ferrersLegendreQ n x:ℂ) + (Real.pi/2:ℝ)*I*(legendre n x:ℂ))) := by
  let a : ℂ := ((x:ℂ)+1)/((x:ℂ)-1)
  have hMap : Tendsto (fun z : ℂ => (z+1)/(z-1)) (𝓝[lowerHalf] (x:ℂ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(logRatio_continuousAt x hx.2).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [show ((z+1)/(z-1)).im = _ from complexLegendreRatio_im z]
    exact div_nonneg (by linarith [show z.im < 0 from hz]) (normSq_nonneg _)
  have hai : a.im = 0 := by dsimp [a]; rw [cutRatio_value, Complex.ofReal_im]
  have hLog := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (cutRatio_re_neg hx) hai).comp hMap
  have h := neumann_tendsto_of_log n lowerHalf (fun _ => lowerHalf_in_cutDomain) hLog
  have he :
      (1/2:ℂ)*complexLegendre n (x:ℂ)*(↑(Real.log ‖a‖) + (Real.pi:ℂ)*I) -
        ((legendreLogRemainder n).map Complex.ofRealHom).eval (x:ℂ) =
        (ferrersLegendreQ n x:ℂ) + (Real.pi/2:ℝ)*I*(legendre n x:ℂ) := by
    rw [complexLegendre_ofReal, legendreLogRemainder_ofReal, ferrersLegendreQ,
      show ‖a‖ = (1+x)/(1-x) from cutRatio_norm hx]
    push_cast
    ring
  rw [he] at h
  exact h

end

end PersymmetricExtremals.Chains.SineContinuum
