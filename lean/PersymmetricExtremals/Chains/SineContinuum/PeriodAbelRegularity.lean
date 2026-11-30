import PersymmetricExtremals.Chains.SineContinuum.ProfileAbelObjects
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormParameter
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Endpoint and derivative bounds for the profile in §6.6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Filter LegendreForm MeasureTheory Real Set
open scoped Interval Topology

private theorem profileAbel_parameter_bounds {v : ℝ} (hv : v ∈ Ioo 0 1) :
    v/4 ≤ profileAbelParameter v ∧ profileAbelParameter v ≤ v/2 := by
  have hs : 0 ≤ sqrt (1-v) := sqrt_nonneg _
  have hsq : sqrt (1-v)^2 = 1-v := sq_sqrt (sub_nonneg.mpr hv.2.le)
  have hs1 : sqrt (1-v) ≤ 1 := by nlinarith [hv.1]
  have hprod : 0 ≤ sqrt (1-v)*(1-sqrt (1-v)) := mul_nonneg hs (by linarith)
  unfold profileAbelParameter
  constructor <;> nlinarith

private theorem profileAbelParameter_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt profileAbelParameter (1/(4*sqrt (1-v))) v := by
  have h := (((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v)).sqrt
    (sub_pos.mpr hv.2).ne')
  have hh := ((hasDerivAt_const v (1:ℝ)).sub h).div_const 2
  refine (show HasDerivAt profileAbelParameter _ v from hh).congr_deriv ?_
  change (0-(0-1)/(2*sqrt (1-v)))/2 = _
  field_simp [(sqrt_pos_of_pos (sub_pos.mpr hv.2)).ne']
  ring

private theorem profileAbel_hypergeometric_bounds {v : ℝ} (hv : v ∈ Ioo 0 1) :
    let p := profileAbelParameter v
    0 ≤ hypergeometricF p ∧ hypergeometricF p ≤ 2 ∧
    0 ≤ hypergeometricF (1-p) ∧ hypergeometricF (1-p) ≤ 3*(1-log v) ∧
    0 ≤ parameterFirst p ∧ parameterFirst p ≤ 2 ∧
    0 ≤ parameterFirst (1-p) ∧ parameterFirst (1-p) ≤ 4/v := by
  dsimp only
  let p := profileAbelParameter v
  rcases profileAbel_parameter_bounds hv with ⟨hpL,hpR⟩
  have hp0 : 0 < p := by dsimp [p]; linarith [hv.1]
  have hp2 : p < 1/2 := by dsimp [p]; linarith [hv.2]
  have hp : p ∈ Ico 0 1 := ⟨hp0.le, by linarith⟩
  have hq : 1-p ∈ Ico 0 1 := ⟨by linarith, by linarith⟩
  have hp1 : 0 < 1-p := by linarith
  have hlp : log p ≤ 0 := log_nonpos hp.1 hp.2.le
  have hlq : log (1-p) ≤ 0 := log_nonpos hq.1 hq.2.le
  have hpi : 1/π ≤ (1:ℝ) := by
    apply (div_le_iff₀ pi_pos).2
    linarith only [Real.pi_gt_three]
  have hLog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hLog4 : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num, log_mul two_ne_zero two_ne_zero]
    linarith only [hLog2]
  have hlqL : -1 ≤ log (1-p) := by
    have h := log_le_log (by norm_num : (0:ℝ)<1/2) (show (1:ℝ)/2 ≤ 1-p by linarith)
    rw [log_div one_ne_zero two_ne_zero, log_one, zero_sub] at h
    linarith only [h,hLog2]
  have hlpL : log v-2 ≤ log p := by
    have h := log_le_log (div_pos hv.1 (by norm_num : (0:ℝ)<4))
      (show v/4 ≤ p from hpL)
    rw [log_div hv.1.ne' (by norm_num : (4:ℝ)≠0)] at h
    linarith only [h,hLog4]
  have hlv := log_nonpos hv.1.le hv.2.le
  obtain ⟨hFL,hFU⟩ := parameter_value_bounds hp
  obtain ⟨hGL,hGU⟩ := parameter_value_bounds hq
  obtain ⟨hPL,hPU,-⟩ := parameter_derivative_bounds hp
  obtain ⟨hQL,hQU,-⟩ := parameter_derivative_bounds hq
  rw [sub_sub_cancel] at hGL hGU hQU
  refine ⟨by linarith only [hFL,hlq], ?_, by linarith only [hGL,hlp], ?_,
    hPL, ?_, hQL, ?_⟩
  · have h := mul_le_mul_of_nonpos_right hpi hlq
    linarith only [hFU,h,hlqL]
  · have h := mul_le_mul_of_nonpos_right hpi hlp
    linarith only [hGU,h,hlpL,hlv]
  · exact hPU.trans ((div_le_iff₀ hp1).2 (by linarith))
  · apply hQU.trans
    exact (div_le_div_iff₀ hp0 hv.1).2
      ((mul_le_mul_of_nonneg_right hpi hv.1.le).trans (by linarith only [hpL]))

theorem profileAbelPhi_log_bound {v : ℝ} (hv : v ∈ Ioo 0 1) :
    0 ≤ profileAbelPhi v ∧ profileAbelPhi v ≤ 36*sqrt v*(1-log v)^2 := by
  obtain ⟨hF0,hF1,hG0,hG1,-⟩ := profileAbel_hypergeometric_bounds hv
  refine ⟨by unfold profileAbelPhi; positivity, ?_⟩
  unfold profileAbelPhi
  calc
    _ ≤ sqrt v*(2:ℝ)^2*(3*(1-log v))^2 := by gcongr
    _ = _ := by ring

def profileAbelPhiSlope (v : ℝ) : ℝ :=
  let p := profileAbelParameter v
  let F := hypergeometricF p
  let G := hypergeometricF (1-p)
  F^2*G^2/(2*sqrt v)+
    sqrt v*F*parameterFirst p*G^2/(2*sqrt (1-v))-
    sqrt v*F^2*G*parameterFirst (1-p)/(2*sqrt (1-v))

theorem profileAbelPhi_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt profileAbelPhi (profileAbelPhiSlope v) v := by
  let p := profileAbelParameter v
  have hb := profileAbel_parameter_bounds hv
  have hp : 0 < p := by dsimp [p]; linarith [hb.1,hv.1]
  have hq : 0 < 1-p := by dsimp [p]; linarith [hb.2,hv.2]
  have hpn : ‖p‖ < 1 := by rw [Real.norm_of_nonneg hp.le]; linarith
  have hqn : ‖1-p‖ < 1 := by rw [Real.norm_of_nonneg hq.le]; linarith
  have hP := (parameter_hasDerivAt hpn).comp v (profileAbelParameter_hasDerivAt hv)
  have hQ := (parameter_hasDerivAt hqn).comp v
    ((hasDerivAt_const v (1:ℝ)).sub (profileAbelParameter_hasDerivAt hv))
  have h := (((hasDerivAt_id v).sqrt hv.1.ne').mul (hP.pow 2)).mul (hQ.pow 2)
  refine (show HasDerivAt profileAbelPhi _ v from h).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat]
  unfold profileAbelPhiSlope
  field_simp [(sqrt_pos_of_pos hv.1).ne', (sqrt_pos_of_pos (sub_pos.mpr hv.2)).ne']
  ring

private theorem profileAbelPhiSlope_bound {v : ℝ} (hv : v ∈ Ioo 0 1) :
    |profileAbelPhiSlope v| ≤ 128*(1-log v)^2/(sqrt v*sqrt (1-v)) := by
  let p := profileAbelParameter v
  let F := hypergeometricF p
  let G := hypergeometricF (1-p)
  let L := 1-log v
  let s := sqrt v
  let t := sqrt (1-v)
  let A := F^2*G^2/2*t
  let B := v*F*parameterFirst p*G^2/2
  let C := v*F^2*G*parameterFirst (1-p)/2
  obtain ⟨hF₀,hF₁,hG₀,hG₁,hD₀,hD₁,hE₀,hE₁⟩ := profileAbel_hypergeometric_bounds hv
  have hs : 0 < s := sqrt_pos_of_pos hv.1
  have ht : 0 < t := sqrt_pos_of_pos (sub_pos.mpr hv.2)
  have hss : s^2 = v := sq_sqrt hv.1.le
  have ht1 : t ≤ 1 := by dsimp [t]; rw [sqrt_le_iff]; exact ⟨by norm_num, by linarith [hv.1]⟩
  have hL : 1 ≤ L := by dsimp [L]; linarith [log_nonpos hv.1.le hv.2.le]
  change 0 ≤ F at hF₀
  change F ≤ 2 at hF₁
  change 0 ≤ G at hG₀
  change G ≤ 3*L at hG₁
  change 0 ≤ parameterFirst p at hD₀
  change parameterFirst p ≤ 2 at hD₁
  change 0 ≤ parameterFirst (1-p) at hE₀
  change parameterFirst (1-p) ≤ 4/v at hE₁
  have hv0 : 0 ≤ v := hv.1.le
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have ha : 0 ≤ A := by dsimp only [A]; positivity
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  have hA : A ≤ 18*L^2 := by
    calc
      A ≤ (2:ℝ)^2*(3*L)^2/2*1 := by dsimp only [A]; gcongr
      _ = _ := by ring
  have hB : B ≤ 18*L^2 := by
    have hv' : v ≤ 1 := hv.2.le
    calc
      B ≤ 1*2*2*(3*L)^2/2 := by dsimp only [B]; gcongr
      _ = _ := by ring
  have hC : C ≤ 24*L := by
    calc
      C ≤ v*(2:ℝ)^2*(3*L)*(4/v)/2 := by dsimp only [C]; gcongr
      _ = _ := by field_simp [hv.1.ne']; ring
  have he : profileAbelPhiSlope v*(s*t) = A+B-C := by
    change (F^2*G^2/(2*s)+s*F*parameterFirst p*G^2/(2*t)-
      s*F^2*G*parameterFirst (1-p)/(2*t))*(s*t) = A+B-C
    dsimp only [A,B,C]
    rw [← hss]
    field_simp [hs.ne',ht.ne']
  apply (le_div_iff₀ (mul_pos hs ht)).2
  rw [← abs_of_pos (mul_pos hs ht), ← abs_mul, he, abs_le]
  have hLsq : L ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  constructor <;> nlinarith only [ha,hb,hc,hA,hB,hC,hLsq]

theorem period_log_square_majorant {v : ℝ} (hv : v ∈ Ioo 0 1) :
    (1-log v)^2 ≤ 81*v^(-(1/4:ℝ)) := by
  let x := v^(-(1/8:ℝ))
  have hx1 : 1 ≤ x := one_le_rpow_of_pos_of_le_one_of_nonpos hv.1 hv.2.le (by norm_num)
  have hlogx : log x = -(1/8:ℝ)*log v := log_rpow hv.1 _
  have hlog := log_le_sub_one_of_pos (zero_lt_one.trans_le hx1)
  have h : 1-log v ≤ 9*x := by linarith only [hlog,hlogx,hx1]
  calc
    _ ≤ (9*x)^2 := pow_le_pow_left₀ (by linarith [log_nonpos hv.1.le hv.2.le]) h 2
    _ = _ := by
      have hx : x^2 = v^(-(1/4:ℝ)) := by
        rw [show -(1/4:ℝ) = (-(1/8:ℝ))*2 by norm_num, rpow_mul hv.1.le, rpow_two]
      rw [mul_pow,hx]
      norm_num

private theorem period_beta_majorant_integrable :
    IntervalIntegrable (fun v : ℝ => v^(-(3/4:ℝ))*(1-v)^(-(1/2:ℝ))) volume 0 1 := by
  have H := Complex.betaIntegral_convergent
    (u := (1:ℂ)/4) (v := (1:ℂ)/2) (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  apply H.norm.congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro v hv
  change ‖(v:ℂ)^((1:ℂ)/4-1)*(1-(v:ℂ))^((1:ℂ)/2-1)‖ = _
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
    ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hv.2)]
  norm_num [Complex.sub_re, Complex.div_re]

theorem profileAbelPhi_derivative_integrable :
    IntervalIntegrable (deriv profileAbelPhi) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (period_beta_majorant_integrable.const_mul (128*81))).mono'
    (measurable_deriv profileAbelPhi).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with v hv
  rw [(profileAbelPhi_hasDerivAt hv).deriv, Real.norm_eq_abs]
  refine (profileAbelPhiSlope_bound hv).trans ?_
  calc
    _ ≤ 128*(81*v^(-(1/4:ℝ)))/(sqrt v*sqrt (1-v)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (period_log_square_majorant hv) (by norm_num))
        (by positivity)
    _ = _ := by
      rw [sqrt_eq_rpow, sqrt_eq_rpow, div_mul_eq_div_div]
      calc
        _ = (128*81)*((v^(-(1/4:ℝ))/v^(1/2:ℝ))/(1-v)^(1/2:ℝ)) := by ring
        _ = _ := by
          rw [← rpow_sub hv.1, show -(1/4:ℝ)-1/2=-(3/4:ℝ) by norm_num,
            div_eq_mul_inv, ← rpow_neg (sub_nonneg.mpr hv.2.le)]

theorem profileAbelPhi_at_zero : profileAbelPhi 0 = 0 := by simp [profileAbelPhi]

theorem profileAbelPhi_power_bound {v : ℝ} (hv : v ∈ Ioo 0 1) :
    profileAbelPhi v ≤ (36*81)*v^(1/4:ℝ) := by
  refine (profileAbelPhi_log_bound hv).2.trans ?_
  calc
    _ ≤ 36*sqrt v*(81*v^(-(1/4:ℝ))) :=
      mul_le_mul_of_nonneg_left (period_log_square_majorant hv) (by positivity)
    _ = _ := by
      rw [sqrt_eq_rpow]
      calc
        _ = (36*81)*(v^(1/2:ℝ)*v^(-(1/4:ℝ))) := by ring
        _ = _ := by rw [← rpow_add hv.1, show (1/2:ℝ)+ -(1/4)=1/4 by norm_num]

theorem profileAbelPhi_continuousOn : ContinuousOn profileAbelPhi (Icc 0 1) := by
  intro v hv
  by_cases hv0 : v=0
  · subst v
    unfold ContinuousWithinAt
    rw [profileAbelPhi_at_zero]
    have ht : Tendsto (fun v : ℝ => (36*81)*v^(1/4:ℝ)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have hC : Continuous (fun v : ℝ => (36*81)*v^(1/4:ℝ)) :=
        (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).const_mul _
      have h := hC.continuousAt (x:=0) |>.continuousWithinAt (s:=Icc 0 1)
      simpa [ContinuousWithinAt, zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using h
    have hmem : ∀ᶠ v in 𝓝[Icc (0:ℝ) 1] 0, v ∈ Icc 0 1 := self_mem_nhdsWithin
    have hlt : ∀ᶠ v in 𝓝[Icc (0:ℝ) 1] 0, v < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Filter.Eventually.of_forall (fun _ => by unfold profileAbelPhi; positivity)
    · filter_upwards [hmem,hlt] with w hw hw1
      rcases hw.1.eq_or_lt with h0 | hp
      · rw [← h0, profileAbelPhi_at_zero]
        positivity
      · exact profileAbelPhi_power_bound ⟨hp,hw1⟩
  · have hp : profileAbelParameter v ∈ Ioo (0:ℝ) 1 := by
      rcases hv.2.eq_or_lt with h1 | hv1
      · subst v
        norm_num [profileAbelParameter]
      · have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0),hv1⟩
        have h := profileAbel_parameter_bounds hv'
        exact ⟨by linarith [hv'.1,h.1],by linarith [hv'.2,h.2]⟩
    have hq : 1-profileAbelParameter v ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
    have hn (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖x‖ < 1 := by simpa [Real.norm_of_nonneg hx.1.le] using hx.2
    have hc : Continuous profileAbelParameter := by unfold profileAbelParameter; fun_prop
    have hF := (parameter_hasDerivAt (hn _ hp)).continuousAt.comp hc.continuousAt
    have hqC : ContinuousAt (fun x : ℝ => 1-profileAbelParameter x) v :=
      (continuous_const.sub hc).continuousAt
    have hG := ContinuousAt.comp (f := fun x : ℝ => 1-profileAbelParameter x)
      (g := hypergeometricF) (parameter_hasDerivAt (hn _ hq)).continuousAt hqC
    exact ((continuous_sqrt.continuousAt.mul (hF.pow 2)).mul (hG.pow 2)).continuousWithinAt

theorem profileAbelPhi_eq_integral_derivative {v : ℝ} (hv : v ∈ Icc 0 1) :
    profileAbelPhi v = ∫ t in (0:ℝ)..v, deriv profileAbelPhi t := by
  have hS : Icc (0:ℝ) v ⊆ Icc 0 1 := Icc_subset_Icc_right hv.2
  have hI : IntervalIntegrable (deriv profileAbelPhi) volume 0 v :=
    profileAbelPhi_derivative_integrable.mono_set (by rwa [uIcc_of_le hv.1,uIcc_of_le zero_le_one])
  rw [intervalIntegral.integral_deriv_eq_sub_uIoo
    (by rw [uIcc_of_le hv.1]; exact profileAbelPhi_continuousOn.mono hS)
    (fun w hw => by
      rw [uIoo_of_le hv.1] at hw
      exact (profileAbelPhi_hasDerivAt ⟨hw.1,hw.2.trans_le hv.2⟩).differentiableAt)
      hI, profileAbelPhi_at_zero, sub_zero]

end

end PersymmetricExtremals.Chains.SineContinuum
