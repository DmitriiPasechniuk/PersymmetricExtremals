import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDecayOperators
import PersymmetricExtremals.Chains.SineContinuum.ShiftedLegendreLogCutoff

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set
open scoped Interval
noncomputable section

private theorem densityOperator_intervalIntegrable :
    IntervalIntegrable spatialAbelDensityOperator volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (spatialAbelDensityOperator_memLp.integrable (by norm_num))

private theorem fluxDerivative_intervalIntegrable {e : ℝ} (he : e∈Ioo (0:ℝ) 1) :
    IntervalIntegrable spatialAbelDecayFluxDerivative volume e 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le he.2.le]
  exact spatialAbelDecay_F_continuousOn.mono fun _ hx => ⟨he.1.trans_le hx.1,hx.2⟩

private theorem rpow_neg_half {v : ℝ} (hv : 0<v) :
    v^(-(1/2:ℝ))=(sqrt v)⁻¹ := by rw [rpow_neg hv.le,sqrt_eq_rpow]

private theorem mul_rpow_neg_half {v : ℝ} (hv : 0<v) :
    v*v^(-(1/2:ℝ))=sqrt v := by
  calc
    _ = v^(1+(-(1/2:ℝ))) := by rw [rpow_add hv,rpow_one]
    _ = sqrt v := by rw [sqrt_eq_rpow,show 1+(-(1/2:ℝ))=1/2 by ring]

private theorem small_integral {A e : ℝ} (hA : 0≤A) (he : e∈Ioo (0:ℝ) 1)
    (hG : ∀ v∈Ioc (0:ℝ) 1, ‖spatialAbelDensityOperator v‖≤2*A*v^(-(1/2:ℝ))*(1-log v)^2) :
    (∫ v in (0:ℝ)..e, |spatialAbelDensityOperator v|) ≤ 648*A*sqrt e*(1-log e)^2 := by
  let G := spatialAbelDensityOperator
  let C := 162*A*sqrt e*(1-log e)^2
  have hGI : IntervalIntegrable (fun v => |G v|) volume 0 e := by
    have h : IntervalIntegrable G volume 0 e := densityOperator_intervalIntegrable.mono_set (by
      rw [uIcc_of_le he.1.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right he.2.le)
    simpa only [Real.norm_eq_abs] using h.norm
  have hGscaled : IntervalIntegrable (fun t => e*|G (e*t)|) volume 0 1 := by
    have h := hGI.comp_mul_left (c:=e)
    rw [zero_div,div_self he.1.ne'] at h
    exact h.const_mul e
  have hR : IntervalIntegrable (fun t : ℝ => t^(-(3/4:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hRe : (∫ t in (0:ℝ)..1, t^(-(3/4:ℝ)))=4 := by
    rw [integral_rpow (Or.inl (by norm_num)),
      show -(3/4:ℝ)+1=1/4 by norm_num,one_rpow,zero_rpow (by norm_num)]
    norm_num
  have hBound (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : e*|G (e*t)| ≤ C*t^(-(3/4:ℝ)) := by
    have htE : e*t∈Ioc (0:ℝ) 1 :=
      ⟨mul_pos he.1 ht.1,(mul_lt_of_lt_one_right he.1 ht.2).le.trans he.2.le⟩
    have h := hG (e*t) htE
    rw [Real.norm_eq_abs] at h
    have hLog := (spatialAbel_weightedLog_mul_bound ⟨he.1,he.2.le⟩ ht).trans
      (mul_le_mul_of_nonneg_left (period_log_square_majorant ht) (sq_nonneg _))
    calc
      e*|G (e*t)| ≤ e*(2*A*(e*t)^(-(1/2:ℝ))*(1-log (e*t))^2) :=
        mul_le_mul_of_nonneg_left h he.1.le
      _ ≤ e*(2*A*(e*t)^(-(1/2:ℝ))*((1-log e)^2*(81*t^(-(1/4:ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hLog (mul_nonneg (by positivity) (rpow_nonneg htE.1.le _)))
          he.1.le
      _ = _ := by
        rw [mul_rpow he.1.le ht.1.le,
          show -(3/4:ℝ)=(-(1/2:ℝ))+(-(1/4:ℝ)) by ring,rpow_add ht.1]
        unfold C
        rw [← mul_rpow_neg_half he.1]
        ring
  calc
    (∫ v in (0:ℝ)..e, |G v|) = ∫ t in (0:ℝ)..1, e*|G (e*t)| := by
      rw [intervalIntegral.integral_const_mul]
      simpa only [smul_eq_mul,mul_zero,mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (fun v => |G v|)
          (a:=0) (b:=1) e).symm
    _ ≤ ∫ t in (0:ℝ)..1, C*t^(-(3/4:ℝ)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hGscaled (hR.const_mul C) hBound
    _ = _ := by rw [intervalIntegral.integral_const_mul,hRe]; unfold C; ring

private theorem remote_integral {A e : ℝ} (hA : 0≤A) (he : e∈Ioo (0:ℝ) 1)
    (hF : ∀ v∈Ioc (0:ℝ) 1,
      ‖spatialAbelDecayFluxDerivative v‖≤15*A*v^(-(3/2:ℝ))*(1-log v)^2) :
    (∫ v in e..1, |spatialAbelDecayFluxDerivative v|) ≤ 30*A/sqrt e*(1-log e)^2 := by
  let C := 15*A*(1-log e)^2
  have hC : 0≤C := by unfold C; positivity
  have hzero : (0:ℝ) ∉ [[e,1]] := fun h => by
    rw [uIcc_of_le he.2.le] at h
    exact he.1.not_ge h.1
  have hR : IntervalIntegrable (fun v : ℝ => v^(-(3/2:ℝ))) volume e 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have hRe : (∫ v in e..1, v^(-(3/2:ℝ)))≤2/sqrt e := by
    rw [integral_rpow (Or.inr ⟨by norm_num,hzero⟩),
      show -(3/2:ℝ)+1= -(1/2:ℝ) by norm_num,one_rpow,rpow_neg_half he.1]
    simp only [div_eq_mul_inv]
    norm_num
    linarith
  have hFI : IntervalIntegrable (fun v => |spatialAbelDecayFluxDerivative v|) volume e 1 := by
    simpa only [Real.norm_eq_abs] using (fluxDerivative_intervalIntegrable he).norm
  have hBound (v : ℝ) (hv : v∈Icc e 1) :
      |spatialAbelDecayFluxDerivative v|≤C*v^(-(3/2:ℝ)) := by
    have hv₀ := he.1.trans_le hv.1
    have h := hF v ⟨hv₀,hv.2⟩
    rw [Real.norm_eq_abs] at h
    have hLog : (1-log v)^2 ≤ (1-log e)^2 :=
      pow_le_pow_left₀ (by linarith [log_nonpos hv₀.le hv.2])
        (by linarith [Real.log_le_log he.1 hv.1]) 2
    exact h.trans ((mul_le_mul_of_nonneg_left hLog (by positivity)).trans_eq (by unfold C; ring))
  calc
    _ ≤ ∫ v in e..1, C*v^(-(3/2:ℝ)) :=
      intervalIntegral.integral_mono_on he.2.le hFI (hR.const_mul C) hBound
    _ ≤ C*(2/sqrt e) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hRe hC
    _ = _ := by unfold C; ring

/-- The twice-integrated Legendre estimate for the Abel density. -/
theorem spatialAbelDecay_cutoff_pairing :
    ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ, 1≤j →
      |∫ v in (0:ℝ)..1, spatialAbelDensityOperator v*legendreValue j v| ≤
        (20*C)*(1+log (profileFrequency j))^2/profileFrequency j := by
  obtain ⟨A,hA,h⟩ := spatialAbelDecay_pointwise_bounds
  let C := 648*A
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,fun j hj => shiftedLegendre_log_cutoff hC
    spatialAbelDecay_G_continuousOn spatialAbelDecay_H_continuousOn
    (fun _ hv => (spatialAbelDecay_G_hasDerivAt hv).differentiableAt)
    (fun _ hv => spatialAbelDecay_H_hasDerivAt hv) (fun _ hv => spatialAbelDecay_H_eq_flux hv)
    spatialAbelDecay_H_one densityOperator_intervalIntegrable
    (fun _ he => fluxDerivative_intervalIntegrable he)
    (fun _ he => small_integral hA he (fun v hv => (h v hv).1)) ?_ ?_ hj⟩
  · intro e he
    have hG := (h e ⟨he.1,he.2.le⟩).1
    rw [Real.norm_eq_abs] at hG
    calc
      _ ≤ e*(2*A*e^(-(1/2:ℝ))*(1-log e)^2) := mul_le_mul_of_nonneg_left hG he.1.le
      _ = 2*A*sqrt e*(1-log e)^2 := by rw [← mul_rpow_neg_half he.1]; ring
      _ ≤ _ := by gcongr; unfold C; linarith
  · intro e he
    have hH := (h e ⟨he.1,he.2.le⟩).2.1
    rw [Real.norm_eq_abs,rpow_neg_half he.1] at hH
    have hF := remote_integral hA he (fun v hv => (h v hv).2.2)
    calc
      _ ≤ 5*A*(sqrt e)⁻¹*(1-log e)^2+30*A/sqrt e*(1-log e)^2 := add_le_add hH hF
      _ = 35*A/sqrt e*(1-log e)^2 := by ring
      _ ≤ _ := by gcongr; unfold C; linarith

end
end PersymmetricExtremals.Chains.SineContinuum
