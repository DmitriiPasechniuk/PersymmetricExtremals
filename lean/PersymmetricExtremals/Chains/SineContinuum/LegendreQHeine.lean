import PersymmetricExtremals.Chains.SineContinuum.LegendreQPositiveIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The real Heine representation of the Neumann function. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set
open scoped Interval

/-- The kernel of the Heine integral, used on `u < s`. -/
def legendreHeineKernel (u s : ℝ) : ℝ := (sqrt (2*cosh s-2*cosh u))⁻¹

private def heineChart (r z : ℝ) : ℝ := (1-r)*(1-z)/(2*(1+r*z))

private def heineDenominator (r z : ℝ) : ℝ := 1-r^2*z^2

private def heineWeight (r z : ℝ) : ℝ := r*(1-z^2)/heineDenominator r z

private theorem heineDenominator_pos {r z : ℝ} (hr : r ∈ Ioo 0 1) (hz : z ∈ Icc (-1) 1) :
    0 < heineDenominator r z := by
  have hzSq : z^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 1+z by linarith [hz.1])]
  have hrSq : r^2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0 < 1+r by linarith [hr.1])]
  exact sub_pos.mpr ((mul_le_of_le_one_right (sq_nonneg r) hzSq).trans_lt hrSq)

private theorem heineChart_den_pos {r z : ℝ} (hr : r ∈ Ioo 0 1) (hz : z ∈ Icc (-1) 1) :
    0 < 1+r*z := by
  nlinarith [mul_le_mul_of_nonneg_left hz.1 hr.1.le,hr.2]

private theorem heineChart_range {r z : ℝ} (hr : r ∈ Ioo 0 1) (hz : z ∈ Icc (-1) 1) :
    heineChart r z ∈ Icc 0 1 := by
  have hd := mul_pos two_pos (heineChart_den_pos hr hz)
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) (sub_nonneg.mpr hz.2)) hd.le,
    (div_le_iff₀ hd).2 ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ 1+r by linarith [hr.1]) (show 0 ≤ 1+z by linarith [hz.1])]

private theorem heineChart_hasDerivAt {r z : ℝ} (h : 1+r*z ≠ 0) :
    HasDerivAt (heineChart r) (-(1-r^2)/(2*(1+r*z)^2)) z := by
  have hd := ((hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id z).const_mul r)).const_mul 2
  have hn := ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).const_mul (1-r)
  have hc : HasDerivAt (heineChart r) _ z := hn.div hd (mul_ne_zero two_ne_zero h)
  convert hc using 1
  change -(1-r^2)/(2*(1+r*z)^2) =
    ((1-r)*(0-1)*(2*(1+r*z))-(1-r)*(1-z)*(2*(0+r*1)))/(2*(1+r*z))^2
  field_simp [h]
  ring

private theorem heineChart_pullback {r z : ℝ} (hr : r ∈ Ioo 0 1) (hz : z ∈ Icc (-1) 1) :
    let x := (1+r^2)/(2*r)
    2*heineChart r z*(1-heineChart r z)/(x-1+2*heineChart r z) = heineWeight r z ∧
      ((1-r^2)/(2*(1+r*z)^2))/(x-1+2*heineChart r z) = r/heineDenominator r z := by
  have h₁ := heineChart_den_pos hr hz
  have h₂ := heineDenominator_pos hr hz
  have h₃ : 0 < 1-r*z := by nlinarith [mul_le_mul_of_nonneg_left hz.2 hr.1.le,hr.2]
  have hrPlus : 0 < 1+r := by linarith [hr.1]
  have h₄ : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr.2) hrPlus]
  have he : (1+r^2)/(2*r)-1+2*heineChart r z =
      (1-r^2)*(1-r*z)/(2*r*(1+r*z)) := by
    unfold heineChart
    field_simp [hr.1.ne',h₁.ne']
    ring
  dsimp only
  rw [he]
  unfold heineWeight heineChart heineDenominator at *
  constructor <;> field_simp [hr.1.ne',h₁.ne',h₂.ne',h₃.ne',h₄.ne'] <;> ring

private theorem heineWeight_hasDerivAt {r z : ℝ} (h : heineDenominator r z ≠ 0) :
    HasDerivAt (heineWeight r) (-(2*r*z*(1-r^2))/heineDenominator r z^2) z := by
  have hz := (hasDerivAt_id z).pow 2
  have hd := (hasDerivAt_const z (1:ℝ)).sub (hz.const_mul (r^2))
  have hn := ((hasDerivAt_const z (1:ℝ)).sub hz).const_mul r
  have hw : HasDerivAt (heineWeight r) _ z := hn.div hd h
  convert hw using 1
  change -(2*r*z*(1-r^2))/heineDenominator r z^2 =
    (r*(0-2*z^1*1)*heineDenominator r z-r*(1-z^2)*(0-r^2*(2*z^1*1)))/
      heineDenominator r z^2
  unfold heineDenominator at h ⊢
  field_simp [h]
  ring

private theorem heineCentered_continuous (n : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ContinuousOn (fun z => heineWeight r z^n * (r/heineDenominator r z)) (Icc (-1) 1) := by
  have hd : Continuous (heineDenominator r) := by unfold heineDenominator; fun_prop
  have hw : ContinuousOn (heineWeight r) (Icc (-1) 1) :=
    (by fun_prop : ContinuousOn (fun z : ℝ => r*(1-z^2)) (Icc (-1) 1)).div
      hd.continuousOn (fun _ hz => (heineDenominator_pos hr hz).ne')
  exact (hw.pow n).mul (continuousOn_const.div hd.continuousOn
    (fun _ hz => (heineDenominator_pos hr hz).ne'))

private theorem realLegendreQ_centered (n : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    realLegendreQ n ((1+r^2)/(2*r)) =
      2*(∫ z in (0:ℝ)..1, heineWeight r z^n * (r/heineDenominator r z)) := by
  let x := (1+r^2)/(2*r)
  let f (y : ℝ) := (2*y*(1-y)/(x-1+2*y))^n / (x-1+2*y)
  let h (z : ℝ) := -(1-r^2)/(2*(1+r*z)^2)
  let g (z : ℝ) := heineWeight r z^n * (r/heineDenominator r z)
  have hx : 1 < x := by
    apply (lt_div_iff₀ (mul_pos two_pos hr.1)).2
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2.ne)]
  have hq : realLegendreQ n x = ∫ y in (0:ℝ)..1, f y := by
    rw [realLegendreQ_rodrigues_integral n hx,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [f,mul_pow,div_pow,pow_succ,div_div,mul_div_assoc,mul_assoc]
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hcc : [[(-1:ℝ),1]] = Icc (-1:ℝ) 1 := uIcc_of_le hab
  have hf : ContinuousOn f (Icc 0 1) := by
    have ha : ContinuousOn (fun y : ℝ => x-1+2*y) (Icc 0 1) := by fun_prop
    have hd (y : ℝ) (hy : y ∈ Icc 0 1) : x-1+2*y ≠ 0 := by linarith [hy.1]
    exact (((by fun_prop : ContinuousOn (fun y : ℝ => 2*y*(1-y)) (Icc 0 1)).div ha hd).pow n).div ha hd
  have hh : ContinuousOn h [[(-1:ℝ),1]] := by
    rw [hcc]
    exact continuousOn_const.div (by fun_prop) fun _ hz =>
      mul_ne_zero two_ne_zero (pow_ne_zero _ (heineChart_den_pos hr hz).ne')
  have hfImage : ContinuousOn f (heineChart r '' [[(-1:ℝ),1]]) :=
    hf.mono (by rw [hcc]; rintro _ ⟨z,hz,rfl⟩; exact heineChart_range hr hz)
  have he := intervalIntegral.integral_comp_mul_deriv' (f:=heineChart r) (f':=h) (g:=f)
    (a:=(-1:ℝ)) (b:=1) (fun _ hz => heineChart_hasDerivAt (heineChart_den_pos hr (hcc ▸ hz)).ne') hh hfImage
  have he₁ : heineChart r (-1) = 1 := by
    unfold heineChart
    rw [show 1+r*(-1)=1-r by ring,show (1:ℝ)-(-1)=2 by norm_num]
    field_simp [(sub_pos.mpr hr.2).ne']
  have he₂ : heineChart r 1 = 0 := by simp [heineChart]
  rw [he₁,he₂,intervalIntegral.integral_symm (a:=(0:ℝ)) (b:=1)] at he
  have hg : ContinuousOn g (Icc (-1) 1) := heineCentered_continuous n hr
  have hNeg := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=1) g
  have hgEven (z : ℝ) : g (-z)=g z := by simp [g,heineWeight,heineDenominator]
  simp only [hgEven,neg_zero] at hNeg
  calc
    realLegendreQ n x = ∫ y in (0:ℝ)..1, f y := hq
    _ = -(∫ z in (-1:ℝ)..1, (f ∘ heineChart r) z*h z) := by rw [he,neg_neg]
    _ = ∫ z in (-1:ℝ)..1, g z := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro z hz
      have hz' := hcc ▸ hz
      obtain ⟨h₁,h₂⟩ := heineChart_pullback hr hz'
      simp only [Function.comp_apply,f,g,h]
      change 2*heineChart r z*(1-heineChart r z)/(x-1+2*heineChart r z) = _ at h₁
      change ((1-r^2)/(2*(1+r*z)^2))/(x-1+2*heineChart r z) = _ at h₂
      rw [h₁,show -(heineWeight r z^n/(x-1+2*heineChart r z)*
        (-(1-r^2)/(2*(1+r*z)^2))) = heineWeight r z^n*
          (((1-r^2)/(2*(1+r*z)^2))/(x-1+2*heineChart r z)) by ring,h₂]
    _ = (∫ z in (-1:ℝ)..0, g z)+(∫ z in (0:ℝ)..1, g z) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hg.mono (Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc (by norm_num))
        ((hg.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc zero_le_one)).symm
    _ = _ := by rw [← hNeg]; ring

private theorem heineWeight_image {r : ℝ} (hr : r ∈ Ioo 0 1) :
    heineWeight r '' Ioo 0 1 = Ioo 0 r ∧ InjOn (heineWeight r) (Ioo 0 1) := by
  have hs : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by norm_num)
  have hc : ContinuousOn (heineWeight r) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun z : ℝ => r*(1-z^2)) (Icc 0 1)).div
      (by unfold heineDenominator; fun_prop) (fun _ hz => (heineDenominator_pos hr (hs hz)).ne')
  have hrSq : 0 < 1-r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0 < 1+r by linarith [hr.1])]
  have hm : StrictAntiOn (heineWeight r) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro z hz
    rw [interior_Icc] at hz
    have hd := heineDenominator_pos hr (hs (Ioo_subset_Icc_self hz))
    rw [(heineWeight_hasDerivAt hd.ne').deriv]
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos two_pos hr.1) hz.1) hrSq)) (pow_pos hd _)
  have h := hc.image_Ioo_of_strictAntiOn zero_le_one hm
  refine ⟨?_,(hm.mono Ioo_subset_Icc_self).injOn⟩
  simpa [heineWeight,heineDenominator] using h

private theorem heine_radical (r z : ℝ) (hr : r ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    sqrt (1-2*((1+r^2)/(2*r))*heineWeight r z+heineWeight r z^2) =
      (1-r^2)*z/heineDenominator r z := by
  have hd := heineDenominator_pos hr (Icc_subset_Icc_left (by norm_num) (Ioo_subset_Icc_self hz))
  have hrSq : 0 ≤ 1-r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0 < 1+r by linarith [hr.1])]
  have he : 1-2*((1+r^2)/(2*r))*heineWeight r z+heineWeight r z^2 =
      ((1-r^2)*z/heineDenominator r z)^2 := by
    unfold heineWeight heineDenominator at *
    field_simp [hr.1.ne',hd.ne']
    ring
  rw [he,Real.sqrt_sq (div_nonneg (mul_nonneg hrSq hz.1.le) hd.le)]

private theorem realLegendreQ_weight_integral (n : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    let x := (1+r^2)/(2*r)
    IntegrableOn (fun w => w^n/sqrt (1-2*x*w+w^2)) (Ioo 0 r) ∧
      realLegendreQ n x = ∫ w in Ioo 0 r, w^n/sqrt (1-2*x*w+w^2) := by
  let x := (1+r^2)/(2*r)
  let f (w : ℝ) := w^n/sqrt (1-2*x*w+w^2)
  let d (z : ℝ) := -(2*r*z*(1-r^2))/heineDenominator r z^2
  let g (z : ℝ) := heineWeight r z^n * (r/heineDenominator r z)
  have hDeriv (z : ℝ) (hz : z ∈ Ioo 0 1) : HasDerivWithinAt (heineWeight r) (d z) (Ioo 0 1) z :=
    (heineWeight_hasDerivAt (heineDenominator_pos hr
      (Icc_subset_Icc_left (by norm_num) (Ioo_subset_Icc_self hz))).ne').hasDerivWithinAt
  obtain ⟨hImage,hInj⟩ := heineWeight_image hr
  have he (z : ℝ) (hz : z ∈ Ioo 0 1) : |d z| • f (heineWeight r z) = 2*g z := by
    have hd := heineDenominator_pos hr (Icc_subset_Icc_left (by norm_num) (Ioo_subset_Icc_self hz))
    have hrSq : 0 < 1-r^2 := by
      nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0 < 1+r by linarith [hr.1])]
    simp only [d,f,g,smul_eq_mul,x,heine_radical r z hr hz]
    have hp := mul_pos (mul_pos (mul_pos two_pos hr.1) hz.1) hrSq
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (sq_nonneg _))]
    field_simp [hrSq.ne',hz.1.ne',hd.ne']
  have hg : IntegrableOn g (Ioo (0:ℝ) 1) :=
    ((heineCentered_continuous n hr).integrableOn_Icc.mono_set
      (Icc_subset_Icc_left (by norm_num : (-1:ℝ) ≤ 0))).mono_set Ioo_subset_Icc_self
  have hg₂ : IntegrableOn (fun z => 2*g z) (Ioo (0:ℝ) 1) := hg.const_mul 2
  have hInt := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hDeriv hInj f
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDeriv hInj f
  rw [hImage] at hInt hEq
  change IntegrableOn f (Ioo 0 r) ∧ realLegendreQ n x = ∫ w in Ioo 0 r, f w
  constructor
  · exact hInt.mpr (hg₂.congr_fun (fun z hz => (he z hz).symm) measurableSet_Ioo)
  · rw [hEq,setIntegral_congr_fun measurableSet_Ioo he,integral_const_mul,
      realLegendreQ_centered n hr,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

/-- Heine's integral, with absolute integrability, for the real Neumann function. -/
theorem realLegendreQ_heine (n : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => exp (-((n:ℝ)+1/2)*s)*legendreHeineKernel u s) (Ioi u) ∧
      realLegendreQ n (cosh u) = ∫ s in Ioi u, exp (-((n:ℝ)+1/2)*s)*legendreHeineKernel u s := by
  let r := exp (-u)
  let f (w : ℝ) := w^n/sqrt (1-2*cosh u*w+w^2)
  have hr : r ∈ Ioo 0 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  have hx : (1+r^2)/(2*r) = cosh u := by
    rw [cosh_eq u]
    dsimp [r]
    rw [exp_neg]
    field_simp [(exp_pos u).ne']
  obtain ⟨hf,hq⟩ := realLegendreQ_weight_integral n hr
  rw [hx] at hf hq
  have hImage : (fun s => exp (-s)) '' Ioi u = Ioo 0 r := by
    ext w
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨exp_pos _,exp_lt_exp.mpr (neg_lt_neg hs)⟩
    · intro hw
      refine ⟨-log w,?_,by simp [exp_log hw.1]⟩
      have h := log_lt_log hw.1 hw.2
      change log w < log (exp (-u)) at h
      rw [log_exp] at h
      change u < -log w
      linarith
  have hInj : InjOn (fun s => exp (-s)) (Ioi u) := fun _ _ _ _ h => neg_injective (exp_injective h)
  have hDeriv (s : ℝ) (_ : s ∈ Ioi u) :
      HasDerivWithinAt (fun t => exp (-t)) (-exp (-s)) (Ioi u) s := by
    simpa using ((hasDerivAt_neg s).exp).hasDerivWithinAt
  have hPoint (s : ℝ) (hsu : s ∈ Ioi u) :
      |-exp (-s)| • f (exp (-s)) = exp (-((n:ℝ)+1/2)*s)*legendreHeineKernel u s := by
    have hRad : 1-2*cosh u*exp (-s)+(exp (-s))^2 = (2*cosh s-2*cosh u)*exp (-s) := by
      rw [cosh_eq s,exp_neg s]
      field_simp [(exp_pos s).ne']
      ring
    have hs : 0 ≤ 2*cosh s-2*cosh u := by
      have hc : cosh u ≤ cosh s := cosh_le_cosh.mpr (by
        rw [abs_of_pos hu,abs_of_pos (hu.trans hsu)]
        exact hsu.le)
      linarith
    have hsExp : sqrt (exp (-s)) = exp (-s/2) := by
      calc
        _ = sqrt (exp (-s/2)^2) := by
          rw [pow_two,← exp_add,show -s/2+ -s/2 = -s by ring]
        _ = _ := sqrt_sq (exp_nonneg _)
    change |-exp (-s)| * (exp (-s)^n/sqrt (1-2*cosh u*exp (-s)+exp (-s)^2)) =
      exp (-((n:ℝ)+1/2)*s)*(sqrt (2*cosh s-2*cosh u))⁻¹
    rw [abs_neg,abs_of_pos (exp_pos _),hRad,Real.sqrt_mul hs,hsExp,← exp_nat_mul]
    rw [show -((n:ℝ)+1/2)*s = -s+(n:ℝ)*(-s)-(-s/2) by ring,exp_sub,exp_add]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hDeriv hInj f
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj f
  rw [hImage] at hi hEq
  exact ⟨(hi.mp hf).congr_fun hPoint measurableSet_Ioi,
    hq.trans (hEq.trans (setIntegral_congr_fun measurableSet_Ioi hPoint))⟩

end

end PersymmetricExtremals.Chains.SineContinuum
