import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The logarithmic bound, including the two pieces of the integral used in §6.4. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open MeasureTheory Real Set
open scoped Interval

def legendreLogPlus (a : ℝ) : ℝ := max (log a) 0

private theorem heineExpRatio_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v => exp (-v)/v) (Ioi a) := by
  have hi := (integrableOn_exp_neg_Ioi a).const_mul a⁻¹
  apply hi.mono_nonneg ((continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun v hv => div_nonneg (exp_nonneg _) (ha.trans hv).le
  · apply (ae_restrict_iff' measurableSet_Ioi).2
    refine ae_of_all _ fun v hv => ?_
    change exp (-v)/v ≤ a⁻¹*exp (-v)
    rw [div_eq_mul_inv,mul_comm a⁻¹]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (ha.trans hv) ha).2 hv.le) (exp_nonneg _)

private theorem heineExpRatio_bound {a : ℝ} (ha : 0 < a) :
    (∫ v in Ioi a, exp (-v)/v) ≤ exp (-1)+legendreLogPlus (1/a) := by
  let f (v : ℝ) := exp (-v)/v
  have hi : IntegrableOn f (Ioi a) := heineExpRatio_integrable ha
  have hOne : IntegrableOn f (Ioi 1) := heineExpRatio_integrable zero_lt_one
  have hTail : (∫ v in Ioi (1:ℝ), f v) ≤ exp (-1) := by
    rw [← integral_exp_neg_Ioi 1]
    exact setIntegral_mono_on hOne (integrableOn_exp_neg_Ioi 1) measurableSet_Ioi
      (fun v hv => div_le_self (exp_nonneg _) hv.le)
  by_cases h : a ≤ 1
  · have hInv : IntegrableOn (fun v : ℝ => 1/v) (Ioc a 1) :=
      ((continuousOn_const.div continuousOn_id fun v hv => (ha.trans_le hv.1).ne').integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hNear : (∫ v in a..1, f v) ≤ log (1/a) := by
      rw [← integral_one_div_of_pos ha zero_lt_one,intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
      exact setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) hInv measurableSet_Ioc (fun v hv =>
        (div_le_div_iff_of_pos_right (ha.trans hv.1)).2 (exp_le_one_iff.mpr (neg_nonpos.mpr (ha.trans hv.1).le)))
    calc
      _ = (∫ v in a..1, f v)+(∫ v in Ioi (1:ℝ), f v) :=
        (intervalIntegral.integral_interval_add_Ioi hi hOne).symm
      _ ≤ log (1/a)+exp (-1) := add_le_add hNear hTail
      _ ≤ _ := by
        rw [add_comm (log (1/a))]
        exact add_le_add le_rfl (le_max_left (log (1/a)) (0:ℝ))
  · have hSet : Ioi a ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi (le_of_not_ge h)
    have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] f :=
      (ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun v hv =>
        div_nonneg (exp_nonneg _) (zero_lt_one.trans hv).le
    have hm := setIntegral_mono_set hOne hNonneg (ae_of_all _ hSet)
    exact (hm.trans hTail).trans (le_add_of_nonneg_right (le_max_right _ _))

private theorem heineExpRatio_scaled {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    IntegrableOn (fun s => exp (-ν*s)/s) (Ioi a) ∧
      (∫ s in Ioi a, exp (-ν*s)/s) ≤ exp (-1)+legendreLogPlus (1/(ν*a)) := by
  let f (v : ℝ) := exp (-v)/v
  have hi := (integrableOn_Ioi_comp_mul_left_iff f a hν).2 (heineExpRatio_integrable (mul_pos hν ha))
  have hi' : IntegrableOn (fun s => ν*f (ν*s)) (Ioi a) := hi.const_mul ν
  have he (s : ℝ) (hs : s ∈ Ioi a) : ν*f (ν*s) = exp (-ν*s)/s := by
    unfold f
    rw [neg_mul]
    field_simp [hν.ne',(ha.trans hs).ne']
  refine ⟨hi'.congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul]
  exact (integral_comp_mul_left_Ioi' f a hν).le.trans (heineExpRatio_bound (mul_pos hν ha))

private theorem heineNear_majorant {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => (sqrt (2*u*(s-u)))⁻¹) (Ioc u (2*u)) ∧
      (∫ s in u..2*u, (sqrt (2*u*(s-u)))⁻¹) = sqrt 2 := by
  let g (s : ℝ) := (sqrt (2*u))⁻¹*(s-u)^(-(1/2):ℝ)
  have hPow : IntervalIntegrable (fun s : ℝ => s^(-(1/2):ℝ)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hTranslated : IntervalIntegrable (fun s : ℝ => (s-u)^(-(1/2):ℝ)) volume u (2*u) := by
    simpa only [zero_add,two_mul] using hPow.comp_sub_right u
  have hu' : u ≤ 2*u := by linarith
  have hi : IntegrableOn g (Ioc u (2*u)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu').1 (hTranslated.const_mul _)
  have he (s : ℝ) (hs : s ∈ Ioc u (2*u)) : g s = (sqrt (2*u*(s-u)))⁻¹ := by
    simp only [g,rpow_neg (sub_nonneg.mpr hs.1.le),← sqrt_eq_rpow,sqrt_mul (mul_nonneg two_pos.le hu.le)]
    rw [mul_inv_rev,mul_comm]
  have hEval : (∫ s in (0:ℝ)..u, s^(-(1/2):ℝ)) = 2*sqrt u := by
    rw [integral_rpow (Or.inl (by norm_num)),show -(1/2:ℝ)+1=1/2 by norm_num,
      zero_rpow (by norm_num),sub_zero,← sqrt_eq_rpow]
    ring
  refine ⟨hi.congr_fun he measurableSet_Ioc,?_⟩
  rw [intervalIntegral.integral_of_le hu',← setIntegral_congr_fun measurableSet_Ioc he,
    ← intervalIntegral.integral_of_le hu']
  change (∫ s in u..2*u, (sqrt (2*u))⁻¹*(s-u)^(-(1/2):ℝ)) = _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun s : ℝ => s^(-(1/2):ℝ)) u,sub_self]
  rw [show 2*u-u=u by ring,hEval,sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have hTwo : 0 < sqrt (2:ℝ) := sqrt_pos.mpr two_pos
  calc
    _ = (2:ℝ)/sqrt 2 := by field_simp [hTwo.ne',(sqrt_pos.mpr hu).ne']
    _ = _ := (div_eq_iff hTwo.ne').2 (by rw [← sq,sq_sqrt two_pos.le])

theorem realLegendreQ_heine_log_bound (n : ℕ) {u : ℝ} (hu : 0 < u) :
    let ν := (n:ℝ)+1/2
    let f := fun s => exp (-ν*s)*legendreHeineKernel u s
    (∫ s in u..2*u, f s) ≤ sqrt 2 ∧
    (∫ s in Ioi (2*u), f s) ≤ (2/sqrt 3)*(∫ s in Ioi (2*u), exp (-ν*s)/s) ∧
    (∫ s in Ioi (2*u), exp (-ν*s)/s) ≤ exp (-1)+legendreLogPlus (1/(2*ν*u)) ∧
    realLegendreQ n (cosh u) ≤ 2*(1+legendreLogPlus (1/(ν*u))) := by
  let ν := (n:ℝ)+1/2
  let f (s : ℝ) := exp (-ν*s)*legendreHeineKernel u s
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hu₂ : 0 < 2*u := mul_pos two_pos hu
  have hLe : u ≤ 2*u := by linarith
  obtain ⟨hi,hQ⟩ : IntegrableOn f (Ioi u) ∧ realLegendreQ n (cosh u) = ∫ s in Ioi u, f s :=
    realLegendreQ_heine n hu
  obtain ⟨hNearInt,hNearEq⟩ := heineNear_majorant hu
  have hNear : (∫ s in u..2*u, f s) ≤ sqrt 2 := by
    rw [← hNearEq,intervalIntegral.integral_of_le hLe,intervalIntegral.integral_of_le hLe]
    apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) hNearInt measurableSet_Ioc
    intro s hs
    have hLower : 2*u*(s-u) ≤ 2*cosh s-2*cosh u := by
      have hl := (legendreHeine_radicand_bounds hu hs.1.le).2
      nlinarith [sq_nonneg (s-u)]
    have hp : 0 < 2*u*(s-u) := mul_pos hu₂ (sub_pos.mpr hs.1)
    have hExp : exp (-ν*s) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) (hu.trans hs.1).le)
    change exp (-ν*s)*(sqrt (2*cosh s-2*cosh u))⁻¹ ≤ _
    have hInv := (inv_le_inv₀ (sqrt_pos.mpr (hp.trans_le hLower)) (sqrt_pos.mpr hp)).2 (sqrt_le_sqrt hLower)
    exact (mul_le_mul_of_nonneg_right hExp (inv_nonneg.mpr (sqrt_nonneg _))).trans (by simpa only [one_mul] using hInv)
  obtain ⟨hRatioInt,hRatio⟩ := heineExpRatio_scaled hν hu₂
  rw [show ν*(2*u)=2*ν*u by ring] at hRatio
  let c := (2:ℝ)/sqrt 3
  have hc : 0 < sqrt (3:ℝ) := sqrt_pos.mpr (by norm_num)
  have hc₀ : 0 ≤ c := div_nonneg two_pos.le hc.le
  have hTail : (∫ s in Ioi (2*u), f s) ≤ c*(∫ s in Ioi (2*u), exp (-ν*s)/s) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hLe)) (hRatioInt.const_mul c) measurableSet_Ioi
    intro s hs
    have hs₀ : 0 < s := hu₂.trans hs
    have hs' : u < s := hLe.trans_lt hs
    have hProduct : 0 ≤ (s-2*u)*(s+2*u) := mul_nonneg (by linarith [mem_Ioi.mp hs]) (by positivity)
    have h₁ : 3/4*s^2 ≤ 2*cosh s-2*cosh u := by
      have hD := (legendreHeine_radicand_bounds hu hs'.le).2
      nlinarith [hProduct]
    have hSq : (sqrt 3/2*s)^2 = 3/4*s^2 := by
      rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    have hp : 0 < sqrt 3/2*s := mul_pos (div_pos hc two_pos) hs₀
    have hRoot : sqrt 3/2*s ≤ sqrt (2*cosh s-2*cosh u) := by
      apply le_sqrt_of_sq_le
      rw [hSq]
      exact h₁
    have hInv := (inv_le_inv₀ (hp.trans_le hRoot) hp).2 hRoot
    change exp (-ν*s)*(sqrt (2*cosh s-2*cosh u))⁻¹ ≤ c*(exp (-ν*s)/s)
    calc
      _ ≤ exp (-ν*s)*(sqrt 3/2*s)⁻¹ := mul_le_mul_of_nonneg_left hInv (exp_nonneg _)
      _ = _ := by dsimp [c]; field_simp [hc.ne',hs₀.ne']
  refine ⟨hNear,hTail,hRatio,?_⟩
  have hLog : legendreLogPlus (1/(2*ν*u)) ≤ legendreLogPlus (1/(ν*u)) := by
    apply max_le_max_right
    exact log_le_log (by positivity : 0 < (1:ℝ)/(2*ν*u))
      (one_div_le_one_div_of_le (mul_pos hν hu) (by nlinarith [mul_nonneg hν.le hu.le]))
  have h₂ : sqrt (2:ℝ) ≤ 17/12 := (sqrt_le_iff).2 (by norm_num)
  have hc' : c ≤ 7/6 := by
    have h := (le_sqrt (by norm_num : (0:ℝ)≤12/7) (by norm_num : (0:ℝ)≤3)).2 (by norm_num)
    unfold c
    exact (div_le_iff₀ hc).2 (by linarith)
  have hExp : exp (-1:ℝ) ≤ 1/2 := by
    rw [exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) two_pos).2 exp_one_gt_two.le
  have hCoeff : c ≤ (2:ℝ) := hc'.trans (by norm_num)
  have hLog₀ : 0 ≤ legendreLogPlus (1/(2*ν*u)) := le_max_right _ _
  calc
    _ = (∫ s in u..2*u, f s)+(∫ s in Ioi (2*u), f s) :=
      hQ.trans (intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hLe))).symm
    _ ≤ sqrt 2+c*(exp (-1)+legendreLogPlus (1/(2*ν*u))) :=
      add_le_add hNear (hTail.trans (mul_le_mul_of_nonneg_left hRatio hc₀))
    _ ≤ 17/12+(7/6)*(1/2)+(2:ℝ)*legendreLogPlus (1/(ν*u)) := by
      rw [mul_add,← add_assoc]
      exact add_le_add (add_le_add h₂ (mul_le_mul hc' hExp (exp_nonneg _) (by norm_num)))
        (mul_le_mul hCoeff hLog hLog₀ (by norm_num))
    _ = _ := by ring

end

end PersymmetricExtremals.Chains.SineContinuum
