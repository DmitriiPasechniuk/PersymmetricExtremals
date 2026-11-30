import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelMoments

/-! The Abel primitive is O(s log(s)^2) at the left endpoint. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Interval Topology

private theorem periodAbel_endpoint_majorant_integral :
    (∫ t in Ioo (0:ℝ) 1, (sqrt (1-t))⁻¹) = 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => (sqrt t)⁻¹) 1, sub_self, sub_zero]
  have he : (∫ t in (0:ℝ)..1, (sqrt t)⁻¹) = ∫ t in (0:ℝ)..1, t^(-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le zero_le_one]
    intro t ht
    change (sqrt t)⁻¹ = t^(-(1/2:ℝ))
    rw [rpow_neg ht.1.le, sqrt_eq_rpow]
  rw [he, integral_rpow (r:=-(1/2:ℝ)) (Or.inl (by norm_num))]
  norm_num

private theorem profileAbelPrimitive_scale (s : ℝ) :
    profileAbelPrimitive s = s*(∫ t in Ioo (0:ℝ) 1, profileAbelPhi (s*t)/sqrt (s-s*t)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a:=(0:ℝ)) (b:=1) (fun v => profileAbelPhi v/sqrt (s-v)) s
  rw [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  exact h.symm

theorem profileAbelPrimitive_log_bound {s : ℝ} (hs : s ∈ Ioc 0 1) :
    0 ≤ profileAbelPrimitive s ∧ profileAbelPrimitive s ≤ (2*36*81)*s*(1-log s)^2 := by
  rw [profileAbelPrimitive_scale s]
  let g (t : ℝ) := profileAbelPhi (s*t)/sqrt (s-s*t)
  let C := (36*81)*(1-log s)^2
  have hsL : 0 ≤ -log s := neg_nonneg.mpr (log_nonpos hs.1.le hs.2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 ≤ g t ∧ g t ≤ C*(sqrt (1-t))⁻¹ := by
    have hst : s*t ∈ Ioo 0 1 :=
      ⟨mul_pos hs.1 ht.1, (mul_lt_mul_of_pos_left ht.2 hs.1).trans_le (by simpa using hs.2)⟩
    have htL : 0 ≤ -log t := neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le)
    obtain ⟨h0,h1⟩ := profileAbelPhi_log_bound hst
    have hlog : (1-log (s*t))^2 ≤ (1-log s)^2*(1-log t)^2 := by
      rw [← mul_pow, log_mul hs.1.ne' ht.1.ne']
      apply pow_le_pow_left₀
      · linarith
      · nlinarith only [mul_nonneg hsL htL]
    have ht81 : sqrt t*(1-log t)^2 ≤ 81 := by
      calc
        _ ≤ sqrt t*(81*t^(-(1/4:ℝ))) :=
          mul_le_mul_of_nonneg_left (period_log_square_majorant ht) (sqrt_nonneg _)
        _ = 81*t^(1/4:ℝ) := by
          rw [sqrt_eq_rpow]
          calc
            _ = 81*(t^(1/2:ℝ)*t^(-(1/4:ℝ))) := by ring
            _ = _ := by rw [← rpow_add ht.1, show (1/2:ℝ)+ -(1/4)=1/4 by norm_num]
        _ ≤ 81*1 := mul_le_mul_of_nonneg_left
          (rpow_le_one ht.1.le ht.2.le (by norm_num)) (by norm_num)
        _ = 81 := by norm_num
    have hstS : sqrt (s-s*t) = sqrt s*sqrt (1-t) := by
      rw [show s-s*t=s*(1-t) by ring, sqrt_mul hs.1.le]
    refine ⟨div_nonneg h0 (sqrt_nonneg _), ?_⟩
    unfold g
    calc
      _ ≤ (36*sqrt (s*t)*(1-log (s*t))^2)/sqrt (s-s*t) :=
        div_le_div_of_nonneg_right h1 (sqrt_nonneg _)
      _ ≤ (36*sqrt (s*t)*((1-log s)^2*(1-log t)^2))/sqrt (s-s*t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (sqrt_nonneg _)
      _ = (36*(1-log s)^2)*(sqrt t*(1-log t)^2)*(sqrt (1-t))⁻¹ := by
        rw [hstS, sqrt_mul hs.1.le]
        field_simp [(sqrt_pos_of_pos hs.1).ne',(sqrt_pos_of_pos (sub_pos.mpr ht.2)).ne']
      _ ≤ _ := by
        unfold C
        calc
          _ ≤ (36*(1-log s)^2)*81*(sqrt (1-t))⁻¹ := by gcongr
          _ = _ := by ring
  have hI : IntegrableOn (fun t => C*(sqrt (1-t))⁻¹) (Ioo (0:ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_inv_sqrt_sub zero_le_one)).const_mul C
  have hg : IntegrableOn g (Ioo (0:ℝ) 1) := by
    have hm : Measurable g :=
      (measurable_profileAbelPhi.comp (by fun_prop : Measurable (fun t : ℝ => s*t))).div
        (by fun_prop : Measurable (fun t : ℝ => sqrt (s-s*t)))
    apply hI.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
    rw [Real.norm_of_nonneg (hpoint t ht).1]
    exact (hpoint t ht).2
  refine ⟨mul_nonneg hs.1.le (setIntegral_nonneg measurableSet_Ioo fun t ht => (hpoint t ht).1), ?_⟩
  calc
    _ ≤ s*(∫ t in Ioo (0:ℝ) 1, C*(sqrt (1-t))⁻¹) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on hg hI measurableSet_Ioo
        (fun t ht => (hpoint t ht).2)) hs.1.le
    _ = _ := by rw [integral_const_mul, periodAbel_endpoint_majorant_integral]; unfold C; ring

theorem profileAbelPrimitive_isBigO :
    profileAbelPrimitive =O[𝓝[>] (0:ℝ)] (fun s => s*(log s)^2) := by
  apply IsBigO.of_bound (8*36*81)
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi 0 := self_mem_nhdsWithin
  have hOne : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have hLog : ∀ᶠ s in 𝓝[>] (0:ℝ), log s ≤ -1 :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
  filter_upwards [hpos,hOne,hLog] with s hs₀ hs₁ hsL
  obtain ⟨h0,h1⟩ := profileAbelPrimitive_log_bound ⟨hs₀,hs₁.le⟩
  have hsq : (1-log s)^2 ≤ (2*(-log s))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (mul_nonneg hs₀.le (sq_nonneg _))]
  exact h1.trans <| (mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2*36*81) hs₀.le)).trans_eq (by ring)

end

end PersymmetricExtremals.Chains.SineContinuum
