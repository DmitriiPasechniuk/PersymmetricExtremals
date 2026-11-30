import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineDerivativeWeight
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The change of variables and differentiation of the Heine sum. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

def legendreHeineShiftedIntegrand (n : ℕ) (x v : ℝ) : ℝ :=
  legendreHeineG n (arcosh (x+v))/sqrt (2*v)

def legendreHeineShiftedDerivative (n : ℕ) (x v : ℝ) : ℝ :=
  -(legendreHeineDerivativeWeight n (arcosh (x+v))/sinh (arcosh (x+v))/sqrt (2*v))

private theorem heine_arcosh_change {u : ℝ} (hu : 0 < u) (g : ℝ → ℝ) :
    let f := fun v => g (arcosh (cosh u+v))/sqrt (2*v)
    let h := fun s => (g s*sinh s)*legendreHeineKernel u s
    (IntegrableOn f (Ioi 0) ↔ IntegrableOn h (Ioi u)) ∧
      (∫ v in Ioi (0:ℝ), f v) = ∫ s in Ioi u, h s := by
  let f (v : ℝ) := g (arcosh (cosh u+v))/sqrt (2*v)
  let h (s : ℝ) := (g s*sinh s)*legendreHeineKernel u s
  let p (s : ℝ) := cosh s-cosh u
  have hCosh : 1 < cosh u := one_lt_cosh.mpr hu.ne'
  have hMono : StrictMonoOn cosh (Ioi 0) := by
    intro s hs t ht hst
    have hs' : 0 < s := hs
    have ht' : 0 < t := ht
    exact cosh_lt_cosh.mpr (by simpa only [abs_of_pos hs',abs_of_pos ht'] using hst)
  have hImage : p '' Ioi u = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact sub_pos.mpr (hMono hu (hu.trans hs) hs)
    · intro hv
      have hx : 1 < cosh u+v := hCosh.trans_le (le_add_of_nonneg_right hv.le)
      have hs : u < arcosh (cosh u+v) := by
        have h := (arcosh_lt_arcosh (cosh_pos _) (zero_lt_one.trans hx)).2 (lt_add_of_pos_right _ hv)
        simpa only [arcosh_cosh hu.le] using h
      exact ⟨arcosh (cosh u+v),hs,by simp [p,cosh_arcosh hx.le]⟩
  have hp (s : ℝ) (_ : s ∈ Ioi u) : HasDerivWithinAt p (sinh s) (Ioi u) s :=
    ((hasDerivAt_cosh s).sub_const (cosh u)).hasDerivWithinAt
  have hInj : InjOn p (Ioi u) := by
    intro s hs t ht he
    apply hMono.injOn (hu.trans hs) (hu.trans ht)
    change cosh s-cosh u=cosh t-cosh u at he
    linarith only [he]
  have he (s : ℝ) (hs : s ∈ Ioi u) : |sinh s| • f (p s) = h s := by
    have hpos := hu.trans hs
    simp only [f,h,p,smul_eq_mul,abs_of_pos (sinh_pos_iff.mpr hpos),legendreHeineKernel]
    rw [show cosh u+(cosh s-cosh u)=cosh s by ring,arcosh_cosh hpos.le,
      show 2*(cosh s-cosh u)=2*cosh s-2*cosh u by ring]
    ring
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hp hInj f
  have hE := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hp hInj f
  rw [hImage] at hI hE
  refine ⟨hI.trans ⟨fun hi => hi.congr_fun he measurableSet_Ioi,
    fun hi => hi.congr_fun (fun s hs => (he s hs).symm) measurableSet_Ioi⟩,?_⟩
  exact hE.trans (setIntegral_congr_fun measurableSet_Ioi he)

theorem realLegendreQ_sum_arcosh (n : ℕ) {x : ℝ} (hx : 1 < x) :
    IntegrableOn (legendreHeineShiftedIntegrand n x) (Ioi 0) ∧
      realLegendreQ n x+realLegendreQ (n+1) x =
        ∫ v in Ioi (0:ℝ), legendreHeineShiftedIntegrand n x v := by
  have hu := arcosh_pos hx
  obtain ⟨hI,hEq⟩ := heine_arcosh_change hu (legendreHeineG n)
  obtain ⟨hQInt,hQ⟩ := realLegendreQ_heine_sum n hu
  rw [cosh_arcosh hx.le] at hI hEq hQ
  exact ⟨hI.mpr hQInt,hQ.trans hEq.symm⟩

theorem legendreHeineShiftedIntegrand_hasDerivAt (n : ℕ) {x v : ℝ} (hx : 1 < x) (hv : 0 < v) :
    HasDerivAt (fun y => legendreHeineShiftedIntegrand n y v)
      (legendreHeineShiftedDerivative n x v) x := by
  have hxv : 1 < x+v := hx.trans (lt_add_of_pos_right x hv)
  have h := (hasDerivAt_arcosh hxv).comp x ((hasDerivAt_id x).add_const v)
  have hArcosh : HasDerivAt (fun y => arcosh (y+v)) (sinh (arcosh (x+v)))⁻¹ x := by
    rw [sinh_arcosh hxv.le]
    simpa only [Function.comp_def,id_eq,mul_one] using h
  have hG := (legendreHeineG_hasDerivAt n (arcosh_pos hxv)).comp x hArcosh
  have hF : HasDerivAt (fun y => legendreHeineShiftedIntegrand n y v) _ x :=
    hG.div_const (sqrt (2*v))
  convert hF using 1
  simp [legendreHeineShiftedDerivative,div_eq_mul_inv,mul_assoc]

theorem legendreHeineShiftedDerivative_dominated (n : ℕ) {x₀ x v : ℝ}
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hv : 0 < v) :
    ‖legendreHeineShiftedDerivative n x v‖ ≤ -legendreHeineShiftedDerivative n x₀ v := by
  let s := arcosh (x+v)
  let s₀ := arcosh (x₀+v)
  have h₀ : 1 < x₀+v := hx₀.trans (lt_add_of_pos_right x₀ hv)
  have hShift : x₀+v ≤ x+v := add_le_add hx le_rfl
  have h₁ : 1 < x+v := h₀.trans_le hShift
  have hs₀ : 0 < s₀ := arcosh_pos h₀
  have hss : s₀ ≤ s := (arcosh_le_arcosh (zero_lt_one.trans h₀) (zero_lt_one.trans h₁)).2
    hShift
  have hs : 0 < s := hs₀.trans_le hss
  have hh := (legendreHeineDerivativeWeight_strictAnti n).antitoneOn hs₀ hs hss
  have hWeight : legendreHeineDerivativeWeight n s/sinh s ≤ legendreHeineDerivativeWeight n s₀/sinh s₀ :=
    (div_le_div_of_nonneg_right hh (sinh_nonneg_iff.mpr hs.le)).trans
      (div_le_div_of_nonneg_left (legendreHeineDerivativeWeight_pos n hs₀).le
        (sinh_pos_iff.mpr hs₀) (sinh_strictMono.monotone hss))
  have hNonneg : 0 ≤ legendreHeineDerivativeWeight n s/sinh s/sqrt (2*v) :=
    div_nonneg (div_nonneg (legendreHeineDerivativeWeight_pos n hs).le
      (sinh_nonneg_iff.mpr hs.le)) (sqrt_nonneg _)
  change ‖-(legendreHeineDerivativeWeight n s/sinh s/sqrt (2*v))‖ ≤
    - -(legendreHeineDerivativeWeight n s₀/sinh s₀/sqrt (2*v))
  rw [norm_neg,Real.norm_of_nonneg hNonneg,neg_neg]
  exact div_le_div_of_nonneg_right hWeight (sqrt_nonneg _)

theorem legendreHeineShiftedDerivative_majorant (n : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v => -legendreHeineShiftedDerivative n (cosh u) v) (Ioi 0) ∧
      (∫ v in Ioi (0:ℝ), -legendreHeineShiftedDerivative n (cosh u) v) =
        legendreHeineTransform (legendreHeineDerivativeWeight n) u := by
  let g (s : ℝ) := legendreHeineDerivativeWeight n s/sinh s
  obtain ⟨hI,hEq⟩ := heine_arcosh_change hu g
  have he (s : ℝ) (hs : s ∈ Ioi u) :
      (g s*sinh s)*legendreHeineKernel u s = legendreHeineDerivativeWeight n s*legendreHeineKernel u s := by
    dsimp [g]
    rw [div_mul_cancel₀ _ (sinh_pos_iff.mpr (hu.trans hs)).ne']
  have hBase := legendreHeineDerivativeWeight_integrable n hu
  simp only [legendreHeineShiftedDerivative,neg_neg]
  exact ⟨hI.mpr (hBase.congr_fun (fun s hs => (he s hs).symm) measurableSet_Ioi),
    hEq.trans (setIntegral_congr_fun measurableSet_Ioi he)⟩

private theorem heine_arcosh_measurable : Measurable arcosh := by
  unfold arcosh
  have h : Continuous (fun x : ℝ => x+sqrt (x^2-1)) := by fun_prop
  exact measurable_log.comp h.measurable

private theorem legendreHeineShiftedIntegrand_measurable (n : ℕ) (x : ℝ) :
    Measurable (legendreHeineShiftedIntegrand n x) := by
  have h : Measurable (legendreHeineG n) := by
    have hN : Continuous (fun s : ℝ => exp (-((n:ℝ)+1)*s)) := by fun_prop
    have hD : Continuous (fun s : ℝ => sinh (s/2)) := by fun_prop
    exact hN.measurable.div hD.measurable
  have hA : Measurable (fun v => arcosh (x+v)) :=
    heine_arcosh_measurable.comp (continuous_const.add continuous_id).measurable
  have hS : Continuous (fun v : ℝ => sqrt (2*v)) := by fun_prop
  exact (h.comp hA).div hS.measurable

private theorem legendreHeineShiftedDerivative_measurable (n : ℕ) (x : ℝ) :
    Measurable (legendreHeineShiftedDerivative n x) := by
  have hA : Measurable (fun v => arcosh (x+v)) :=
    heine_arcosh_measurable.comp (continuous_const.add continuous_id).measurable
  have hS : Continuous (fun v : ℝ => sqrt (2*v)) := by fun_prop
  exact ((((legendreHeineDerivativeWeight_measurable n).comp hA).div
    (continuous_sinh.measurable.comp hA)).div hS.measurable).neg

theorem realLegendreQ_sum_hasDerivAt_heine (n : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y => realLegendreQ n y + realLegendreQ (n+1) y)
      (-legendreHeineTransform (legendreHeineDerivativeWeight n) (arcosh x)) x := by
  let x₀ := (1+x)/2
  let S := Ioi (0:ℝ)
  let μ := volume.restrict S
  let F := legendreHeineShiftedIntegrand n
  let F' := legendreHeineShiftedDerivative n
  let b (v : ℝ) := -F' x₀ v
  have hx₀ : 1 < x₀ := by dsimp [x₀]; linarith
  have hx₁ : x₀ < x := by dsimp [x₀]; linarith
  have hu₀ := arcosh_pos hx₀
  have hCos₀ := cosh_arcosh hx₀.le
  have hBi := (legendreHeineShiftedDerivative_majorant n hu₀).1
  rw [hCos₀] at hBi
  have hB : Integrable b μ := hBi
  have hNhds : Ioi x₀ ∈ 𝓝 x := Ioi_mem_nhds hx₁
  have hMeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Filter.Eventually.of_forall fun y => (legendreHeineShiftedIntegrand_measurable n y).aestronglyMeasurable
  have hInt : Integrable (F x) μ := (realLegendreQ_sum_arcosh n hx).1
  have hMeas' : AEStronglyMeasurable (F' x) μ := (legendreHeineShiftedDerivative_measurable n x).aestronglyMeasurable
  have hDom : ∀ᵐ v ∂μ, ∀ y ∈ Ioi x₀, ‖F' y v‖ ≤ b v := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun v hv y hy => legendreHeineShiftedDerivative_dominated n hx₀ hy.le hv
  have hDif : ∀ᵐ v ∂μ, ∀ y ∈ Ioi x₀, HasDerivAt (fun t => F t v) (F' y v) y := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun v hv y hy => legendreHeineShiftedIntegrand_hasDerivAt n (hx₀.trans hy) hv
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hNhds hMeas hInt hMeas' hDom hB hDif).2
  have hEventual : ∀ᶠ y in 𝓝 x, y ∈ Ioi x₀ := hNhds
  have he : (fun y => ∫ v, F y v ∂μ) =ᶠ[𝓝 x] (fun y => realLegendreQ n y+realLegendreQ (n+1) y) :=
    hEventual.mono fun y hy => (realLegendreQ_sum_arcosh n (hx₀.trans hy)).2.symm
  have hVal := (legendreHeineShiftedDerivative_majorant n (arcosh_pos hx)).2
  rw [cosh_arcosh hx.le] at hVal
  have hEq : (∫ v, F' x v ∂μ) = -legendreHeineTransform (legendreHeineDerivativeWeight n) (arcosh x) := by
    change (∫ v in Ioi (0:ℝ), legendreHeineShiftedDerivative n x v) = _
    rw [← hVal,integral_neg,neg_neg]
  rw [← hEq]
  exact h.congr_of_eventuallyEq he.symm

end

end PersymmetricExtremals.Chains.SineContinuum
