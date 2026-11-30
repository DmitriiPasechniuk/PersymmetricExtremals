import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineBounds
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineSum
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! The endpoint asymptotic and convergence of the Heine transform. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

private theorem heineRadicand_pos {u s : ℝ} (hu : 0 < u) (hs : u < s) :
    0 < 2*cosh s-2*cosh u :=
  (mul_pos (mul_pos two_pos (sinh_pos_iff.mpr hu)) (sub_pos.mpr hs)).trans_le
    (legendreHeine_radicand_bounds hu hs.le).1

theorem legendreHeineKernel_eq_rpow {u s : ℝ} (hu : 0 < u) (hs : u < s) :
    legendreHeineKernel u s = (2*cosh s-2*cosh u)^(-(1/2):ℝ) := by
  rw [legendreHeineKernel,rpow_neg (heineRadicand_pos hu hs).le,← sqrt_eq_rpow]

theorem legendreHeineKernel_isEquivalent {u : ℝ} (hu : 0 < u) :
    legendreHeineKernel u ~[𝓝[>] u] fun s => (2*sinh u*(s-u))^(-(1/2):ℝ) := by
  let q (s : ℝ) := (2*cosh s-2*cosh u)/(s-u)
  let k (s : ℝ) := (sqrt (2*sinh u*(s-u)))⁻¹
  have hC : 0 < 2*sinh u := mul_pos two_pos (sinh_pos_iff.mpr hu)
  have hDeriv : HasDerivWithinAt (fun s => 2*cosh s) (2*sinh u) (Ioi u) u :=
    ((hasDerivAt_cosh u).const_mul 2).hasDerivWithinAt
  have hQ : Tendsto q (𝓝[>]u) (𝓝 (2*sinh u)) := by
    simpa only [q,slope_fun_def_field] using
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hDeriv
  have hc : Tendsto (fun _ : ℝ => 2*sinh u) (𝓝[>]u) (𝓝 (2*sinh u)) := tendsto_const_nhds
  have hRatio : Tendsto (fun s => (2*sinh u)/q s) (𝓝[>]u) (𝓝 1) := by
    change Tendsto ((fun _ : ℝ => 2*sinh u)/q) (𝓝[>]u) (𝓝 1)
    simpa only [div_self hC.ne'] using hc.div hQ hC.ne'
  have hSqrt : Tendsto (fun s => sqrt ((2*sinh u)/q s)) (𝓝[>]u) (𝓝 1) := by
    simpa only [sqrt_one] using hRatio.sqrt
  have hsEventually : ∀ᶠ s in 𝓝[>]u, u < s := self_mem_nhdsWithin
  have hEq : (fun s => sqrt ((2*sinh u)/q s)) =ᶠ[𝓝[>]u] legendreHeineKernel u / k := by
    filter_upwards [hsEventually] with s hs
    have hDen := (heineRadicand_pos hu hs).ne'
    have hNear := mul_pos hC (sub_pos.mpr hs)
    change sqrt ((2*sinh u)/q s) = legendreHeineKernel u s/k s
    rw [legendreHeineKernel,show k s = (sqrt (2*sinh u*(s-u)))⁻¹ from rfl,
      inv_div_inv,← sqrt_div hNear.le]
    congr 1
    dsimp [q]
    field_simp [hDen,(sub_pos.mpr hs).ne']
  refine (isEquivalent_of_tendsto_one (hSqrt.congr' hEq)).congr_right ?_
  filter_upwards [hsEventually] with s hs
  rw [rpow_neg (mul_pos hC (sub_pos.mpr hs)).le,← sqrt_eq_rpow]

private theorem heineIntegrand_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {u : ℝ} (hu : 0 < u) : ContinuousOn (fun s => g s*legendreHeineKernel u s) (Ioi u) := by
  have hRad : Continuous (fun s : ℝ => 2*cosh s-2*cosh u) := by fun_prop
  have hK : ContinuousOn (legendreHeineKernel u) (Ioi u) := by
    unfold legendreHeineKernel
    exact (continuous_sqrt.comp hRad).continuousOn.inv₀
      (fun _ hs => (sqrt_pos.mpr (heineRadicand_pos hu hs)).ne')
  exact (hg.mono (Ioi_subset_Ioi hu.le)).mul hK

private theorem heineIntegrand_near_integrable {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {u b : ℝ} (hu : 0 < u) (hb : u ≤ b) :
    IntegrableOn (fun s => g s*legendreHeineKernel u s) (Ioc u b) := by
  have hCpos : 0 < 2*sinh u := mul_pos two_pos (sinh_pos_iff.mpr hu)
  let c := (sqrt (2*sinh u))⁻¹
  have hGc : ContinuousOn g (Icc u b) := hg.mono (fun _ hs => hu.trans_le hs.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC u ⟨le_rfl,hb⟩)
  have hPow : IntervalIntegrable (fun s : ℝ => s^(-(1/2):ℝ)) volume 0 (b-u) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hShift : IntervalIntegrable (fun s : ℝ => (s-u)^(-(1/2):ℝ)) volume u b := by
    simpa only [zero_add,sub_add_cancel] using hPow.comp_sub_right u
  have hMaj : IntegrableOn (fun s => (C*c)*(s-u)^(-(1/2):ℝ)) (Ioc u b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 (hShift.const_mul (C*c))
  have hCont : ContinuousOn (fun s => g s*legendreHeineKernel u s) (Ioc u b) :=
    (heineIntegrand_continuousOn hg hu).mono Ioc_subset_Ioi_self
  apply hMaj.mono' (hCont.aestronglyMeasurable measurableSet_Ioc)
  apply (ae_restrict_iff' measurableSet_Ioc).2
  refine ae_of_all _ fun s hs => ?_
  have hRad := (legendreHeine_radicand_bounds hu hs.1.le).1
  have hNear := sqrt_pos.mpr (mul_pos hCpos (sub_pos.mpr hs.1))
  have hBound : legendreHeineKernel u s ≤ (sqrt (2*sinh u*(s-u)))⁻¹ :=
    (inv_le_inv₀ (sqrt_pos.mpr (heineRadicand_pos hu hs.1)) hNear).2 (sqrt_le_sqrt hRad)
  rw [norm_mul,Real.norm_of_nonneg (legendreHeineKernel_pos hu hs.1).le]
  calc
    _ ≤ C*legendreHeineKernel u s :=
      mul_le_mul_of_nonneg_right (hC s (Ioc_subset_Icc_self hs)) (legendreHeineKernel_pos hu hs.1).le
    _ ≤ C*(sqrt (2*sinh u*(s-u)))⁻¹ := mul_le_mul_of_nonneg_left hBound hC₀
    _ = _ := by
      rw [rpow_neg (sub_nonneg.mpr hs.1.le),← sqrt_eq_rpow,sqrt_mul hCpos.le,mul_inv_rev]
      dsimp [c]
      ring

private theorem heineKernel_exp_bound {u s : ℝ} (h : log (4*cosh u) ≤ s) :
    legendreHeineKernel u s ≤ sqrt 2*exp (-(s/2)) := by
  have hExp : 4*cosh u ≤ exp s := by
    simpa only [exp_log (mul_pos (by norm_num : 0 < (4:ℝ)) (cosh_pos u))] using exp_le_exp.mpr h
  have hRad : exp s/2 ≤ 2*cosh s-2*cosh u := by
    rw [cosh_eq]
    linarith only [hExp,exp_pos (-s)]
  have hD : 0 < exp s/2 := by positivity
  calc
    _ ≤ (sqrt (exp s/2))⁻¹ :=
      (inv_le_inv₀ (sqrt_pos.mpr (hD.trans_le hRad)) (sqrt_pos.mpr hD)).2 (sqrt_le_sqrt hRad)
    _ = _ := by rw [sqrt_div (exp_pos s).le,← exp_half,inv_div,div_eq_mul_inv,← exp_neg]

theorem legendreHeineTransform_integrable {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {a u : ℝ} (ha : -(1/2:ℝ) < a) (hu : 0 < u)
    (hDecay : g =O[atTop] fun s => exp (-a*s)) :
    IntegrableOn (fun s => g s*legendreHeineKernel u s) (Ioi u) := by
  obtain ⟨C,hC,hEv⟩ := isBigO_iff'.1 hDecay
  obtain ⟨B,hB⟩ := eventually_atTop.1 hEv
  let b := max u (max B (log (4*cosh u)))
  let β := a+1/2
  have hub : u ≤ b := le_max_left _ _
  have hBb : B ≤ b := (le_max_left B _).trans (le_max_right u _)
  have hLog : log (4*cosh u) ≤ b := (le_max_right B _).trans (le_max_right u _)
  have hβ : 0 < β := by dsimp [β]; linarith
  have hE : IntegrableOn (fun s => exp (-β*s)) (Ioi b) := by
    simpa only [neg_mul] using (integrableOn_Ioi_comp_mul_left_iff (fun s => exp (-s)) b hβ).2
      (integrableOn_exp_neg_Ioi (β*b))
  have hTail : IntegrableOn (fun s => g s*legendreHeineKernel u s) (Ioi b) := by
    have hCont := (heineIntegrand_continuousOn hg hu).mono (Ioi_subset_Ioi hub)
    apply (hE.const_mul (C*sqrt 2)).mono' (hCont.aestronglyMeasurable measurableSet_Ioi)
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine ae_of_all _ fun s hs => ?_
    have hK := legendreHeineKernel_pos hu (hub.trans_lt hs)
    have hG : ‖g s‖ ≤ C*exp (-a*s) := by
      simpa only [Real.norm_of_nonneg (exp_pos (-a*s)).le] using hB s (hBb.trans hs.le)
    rw [norm_mul,Real.norm_of_nonneg hK.le]
    calc
      _ ≤ (C*exp (-a*s))*legendreHeineKernel u s := mul_le_mul_of_nonneg_right hG hK.le
      _ ≤ (C*exp (-a*s))*(sqrt 2*exp (-(s/2))) :=
        mul_le_mul_of_nonneg_left (heineKernel_exp_bound (hLog.trans hs.le)) (by positivity)
      _ = _ := by
        rw [show -β*s = -a*s+ -(s/2) by dsimp [β]; ring,exp_add]
        ring
  rw [← Ioc_union_Ioi_eq_Ioi hub]
  exact (heineIntegrand_near_integrable hg hu hub).union hTail

end

end PersymmetricExtremals.Chains.SineContinuum
