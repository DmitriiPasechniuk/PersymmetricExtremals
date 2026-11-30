import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory Filter
open scoped Interval
noncomputable section

/-- The real majorant for the Euler kernel whose singularity is at `r`. -/
def ellipticLogMajorantKernel (r t : ℝ) : ℝ :=
  (sqrt (t*(1-t)))⁻¹*(sqrt |t-r|)⁻¹

private abbrev invSqrt (t : ℝ) : ℝ := (sqrt t)⁻¹

private theorem invSqrt_integrable {b : ℝ} (hb : 0≤b) :
    IntervalIntegrable invSqrt volume 0 b := by
  apply (intervalIntegral.intervalIntegrable_rpow' (r:=-(1/2:ℝ)) (by norm_num)).congr_uIoo
  rw [uIoo_of_le hb]
  intro t ht
  change t^(-(1/2:ℝ))=(sqrt t)⁻¹
  rw [rpow_neg ht.1.le,sqrt_eq_rpow]

private theorem invSqrt_integral {b : ℝ} (hb : 0≤b) :
    (∫ t in (0:ℝ)..b, invSqrt t)=2*sqrt b := by
  have h : (∫ t in (0:ℝ)..b, invSqrt t) = ∫ t in (0:ℝ)..b, t^(-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hb]
    intro t ht
    change (sqrt t)⁻¹=t^(-(1/2:ℝ))
    rw [rpow_neg ht.1.le,sqrt_eq_rpow]
  rw [h,integral_rpow (r:=-(1/2:ℝ)) (Or.inl (by norm_num)),
    show -(1/2:ℝ)+1=1/2 by norm_num,zero_rpow (by norm_num),sub_zero,sqrt_eq_rpow]
  ring

private theorem compare_integral {a b : ℝ} (hab : a≤b) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t∈Ioo a b, 0≤f t ∧ f t≤g t) :
    IntervalIntegrable f volume a b ∧
      (∫ t in a..b, f t)≤∫ t in a..b, g t := by
  have hI : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hg).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (h t ht).1]
    exact (h t ht).2
  exact ⟨hI,intervalIntegral.integral_mono_on_of_le_Ioo hab hI hg fun t ht => (h t ht).2⟩

private theorem invSqrt_le_two {x : ℝ} (hx : 1/4≤x) : invSqrt x≤2 := by
  have h : (1/2:ℝ)≤sqrt x := by
    calc
      _ = sqrt (1/4) := by rw [show (1/4:ℝ)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
      _ ≤ _ := sqrt_le_sqrt hx
  calc
    _ ≤ (1/2:ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    _ = _ := by norm_num

private def scaledKernel (t : ℝ) : ℝ := invSqrt (t*|t-1|)

private theorem scaledKernel_integral :
    IntervalIntegrable scaledKernel volume 0 2 ∧
      (∫ t in (0:ℝ)..2, scaledKernel t)≤π+2 := by
  have hArc := profileAbel_arcsine_normalization (by norm_num : (1:ℝ)∈Ioc 0 1)
  have hV : Set.EqOn scaledKernel (fun t => invSqrt (t*(1-t))) (Ioo (0:ℝ) 1) := by
    intro t ht
    dsimp only [scaledKernel]
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht.2)]
  have hI₀ : IntervalIntegrable scaledKernel volume 0 1 := by
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hArc.1).congr_uIoo
    rw [uIoo_of_le zero_le_one]
    exact hV.symm
  have hA₀ : (∫ t in (0:ℝ)..1, scaledKernel t)=π := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hV]
    exact hArc.2
  have hBaseI := (invSqrt_integrable zero_le_one).comp_sub_right 1
  have hBaseI' : IntervalIntegrable (fun t => invSqrt (t-1)) volume 1 2 := by
    convert hBaseI using 1 <;> norm_num
  have hBase : (∫ t in (1:ℝ)..2, invSqrt (t-1))=2 := by
    rw [intervalIntegral.integral_comp_sub_right invSqrt 1]
    norm_num [invSqrt_integral]
  have hI₁ := compare_integral (a:=1) (b:=2) (by norm_num) (f:=scaledKernel)
    (by unfold scaledKernel invSqrt; fun_prop) hBaseI'
    (fun t ht => by
      dsimp only [scaledKernel]
      rw [abs_of_pos (sub_pos.mpr ht.1)]
      refine ⟨by positivity,inv_anti₀ (sqrt_pos_of_pos (sub_pos.mpr ht.1)) (sqrt_le_sqrt ?_)⟩
      exact le_mul_of_one_le_left (sub_pos.mpr ht.1).le ht.1.le)
  refine ⟨hI₀.trans hI₁.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁.1,hA₀]
  exact add_le_add le_rfl (hI₁.2.trans_eq hBase)

private theorem kernel_nonneg (r t : ℝ) : 0≤ellipticLogMajorantKernel r t := by
  unfold ellipticLogMajorantKernel
  positivity

private theorem kernel_measurable (r : ℝ) : Measurable (ellipticLogMajorantKernel r) := by
  unfold ellipticLogMajorantKernel
  fun_prop

private theorem near_integral {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) :
    IntervalIntegrable (ellipticLogMajorantKernel r) volume 0 (2*r) ∧
      (∫ t in (0:ℝ)..2*r, ellipticLogMajorantKernel r t)≤2*(π+2) := by
  let J := ellipticLogMajorantKernel r
  have hC (t : ℝ) (ht : t∈Ioo (0:ℝ) 2) : r*J (r*t)=scaledKernel t*invSqrt (1-r*t) := by
    have hA : (r*t)*(1-r*t)=r*(t*(1-r*t)) := by ring
    have hB : |r*t-r|=r*|t-1| := by
      rw [show r*t-r=r*(t-1) by ring,abs_mul,abs_of_pos hr.1]
    unfold J ellipticLogMajorantKernel scaledKernel invSqrt
    rw [hA,hB,sqrt_mul hr.1.le,sqrt_mul hr.1.le,sqrt_mul ht.1.le,sqrt_mul ht.1.le]
    simp only [mul_inv]
    calc
      _ = (r*(sqrt r)⁻¹*(sqrt r)⁻¹)*
          ((sqrt t)⁻¹*(sqrt |t-1|)⁻¹*(sqrt (1-r*t))⁻¹) := by ring
      _ = _ := by rw [mul_assoc r,← mul_inv,mul_self_sqrt hr.1.le,mul_inv_cancel₀ hr.1.ne',one_mul]
  have hcmp := compare_integral (a:=0) (b:=2) (by norm_num) (f:=fun t => r*J (r*t))
    ((kernel_measurable r).comp (measurable_const.mul measurable_id) |>.const_mul r)
    (scaledKernel_integral.1.const_mul 2) (fun t ht => by
      refine ⟨mul_nonneg hr.1.le (kernel_nonneg _ _),?_⟩
      rw [hC t ht,mul_comm (2:ℝ)]
      have hRt : r*t≤1/2 := by
        have h := mul_le_mul hr.2 ht.2.le ht.1.le (by norm_num : (0:ℝ)≤1/4)
        norm_num at h
        exact h
      have hL : 1/4≤1-r*t := by linarith only [hRt]
      exact mul_le_mul_of_nonneg_left (invSqrt_le_two hL) (by unfold scaledKernel; positivity))
  have hscaled := (hcmp.1.comp_mul_left (c:=r⁻¹)).const_mul r⁻¹
  have he : (fun t => r⁻¹*(r*J (r*(r⁻¹*t))))=J := by
    funext t
    rw [← mul_assoc r r⁻¹ t,mul_inv_cancel₀ hr.1.ne',one_mul,← mul_assoc,inv_mul_cancel₀ hr.1.ne',one_mul]
  change IntervalIntegrable (fun t => r⁻¹*(r*J (r*(r⁻¹*t)))) volume (0/r⁻¹) (2/r⁻¹) at hscaled
  rw [he,zero_div,div_inv_eq_mul] at hscaled
  refine ⟨hscaled,?_⟩
  change (∫ t in (0:ℝ)..2*r, J t)≤_
  have hSub : (∫ t in (0:ℝ)..2, r*J (r*t))=∫ t in (0:ℝ)..2*r, J t := by
    rw [intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,mul_zero,mul_comm r (2:ℝ)] using
      (intervalIntegral.smul_integral_comp_mul_left J (a:=0) (b:=2) r)
  rw [← hSub]
  apply hcmp.2.trans
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left scaledKernel_integral.2 (by norm_num)

private theorem middle_integral {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) :
    IntervalIntegrable (ellipticLogMajorantKernel r) volume (2*r) (1/2) ∧
      (∫ t in 2*r..1/2, ellipticLogMajorantKernel r t)≤2*|log r| := by
  have hr₂ : 0<2*r := mul_pos (by norm_num) hr.1
  have hab : 2*r≤1/2 := by linarith only [hr.2]
  have hR : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (2*r) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hab]
    exact fun t ht => (hr₂.trans_le ht.1).ne'
  have hcmp := compare_integral hab (kernel_measurable r) (hR.const_mul 2) (fun t ht => by
    have ht₀ : 0<t := hr₂.trans ht.1
    have ht₁ : 0≤1-t := by linarith only [ht.2]
    have ht₂ : 0<t-r := by linarith only [ht.1,hr.1]
    have htH : t/2≤t-r := by linarith only [ht.1]
    have hRoot : t/2≤sqrt (t*(1-t)*(t-r)) := by
      rw [← sqrt_sq (show 0≤t/2 by positivity)]
      apply sqrt_le_sqrt
      have h : (1/2)*(t/2)≤(1-t)*(t-r) :=
        mul_le_mul (by linarith only [ht.2]) htH (by positivity) ht₁
      nlinarith only [mul_le_mul_of_nonneg_left h ht₀.le]
    refine ⟨kernel_nonneg _ _,?_⟩
    rw [ellipticLogMajorantKernel,abs_of_pos ht₂,← mul_inv,← sqrt_mul (mul_nonneg ht₀.le ht₁)]
    exact (inv_anti₀ (by positivity : 0<t/2) hRoot).trans_eq (by rw [inv_div,div_eq_mul_inv]))
  refine ⟨hcmp.1,hcmp.2.trans ?_⟩
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hr₂ (by norm_num),
    Real.log_div (by norm_num) hr₂.ne',abs_of_nonpos (log_nonpos hr.1.le (hr.2.trans (by norm_num)))]
  have hLog := Real.log_le_log hr.1 (by linarith only [hr.1] : r≤2*r)
  have hHalf : log (1/2)≤0 := log_nonpos (by norm_num) (by norm_num)
  linarith only [hLog,hHalf]

private theorem last_integral {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) :
    IntervalIntegrable (ellipticLogMajorantKernel r) volume (1/2) 1 ∧
      (∫ t in (1/2:ℝ)..1, ellipticLogMajorantKernel r t)≤8 := by
  have h₁ := (invSqrt_integrable (b:=1/2) (by norm_num)).comp_sub_left 1
  have hI : IntervalIntegrable (fun t => invSqrt (1-t)) volume (1/2) 1 := by
    have h := h₁.symm
    norm_num at h
    exact h
  have hE : (∫ t in (1/2:ℝ)..1, invSqrt (1-t))≤2 := by
    rw [intervalIntegral.integral_comp_sub_left invSqrt 1,
      show (1:ℝ)-1=0 by ring,show (1:ℝ)-1/2=1/2 by ring,invSqrt_integral (by norm_num)]
    have hS := sqrt_le_sqrt (by norm_num : (1/2:ℝ)≤1)
    rw [sqrt_one] at hS
    linarith only [hS]
  have hcmp := compare_integral (a:=1/2) (b:=1) (by norm_num) (kernel_measurable r)
    (hI.const_mul 4) (fun t ht => by
      have hT : 0≤t := by linarith only [ht.1]
      have hA : 0<t-r := by linarith only [ht.1,hr.2]
      have hL : 1/4≤t-r := by linarith only [ht.1,hr.2]
      refine ⟨kernel_nonneg _ _,?_⟩
      rw [ellipticLogMajorantKernel,abs_of_pos hA,sqrt_mul hT,mul_inv,
        mul_right_comm]
      have h := mul_le_mul (invSqrt_le_two (by linarith only [ht.1] : (1/4:ℝ)≤t))
        (invSqrt_le_two hL) (by positivity) (by norm_num : (0:ℝ)≤2)
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))
  refine ⟨hcmp.1,hcmp.2.trans ?_⟩
  rw [intervalIntegral.integral_const_mul]
  linarith only [hE]

private theorem ellipticLogMajorant_on_unit {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) :
    IntervalIntegrable (ellipticLogMajorantKernel r) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, ellipticLogMajorantKernel r t)≤2*(π+2)+2*|log r|+8 := by
  obtain ⟨hN,hN'⟩ := near_integral hr
  obtain ⟨hM,hM'⟩ := middle_integral hr
  obtain ⟨hL,hL'⟩ := last_integral hr
  refine ⟨(hN.trans hM).trans hL,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hN.trans hM) hL,
    ← intervalIntegral.integral_add_adjacent_intervals hN hM]
  exact add_le_add (add_le_add hN' hM') hL'

theorem ellipticLogMajorantKernel_integrable {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) :
    IntegrableOn (ellipticLogMajorantKernel r) (Ioo (0:ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (ellipticLogMajorant_on_unit hr).1

theorem ellipticLogMajorantKernel_bound :
    ∃ C : ℝ, 0<C ∧ ∀ r∈Ioc (0:ℝ) (1/4),
      (∫ t in Ioo (0:ℝ) 1, ellipticLogMajorantKernel r t)≤C*(1+|log r|) := by
  refine ⟨2*(π+2)+8,by linarith only [pi_pos],?_⟩
  intro r hr
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  apply (ellipticLogMajorant_on_unit hr).2.trans
  nlinarith only [mul_nonneg (show 0≤(2:ℝ)*(π+2)+8-2 by linarith only [pi_pos]) (abs_nonneg (log r))]

end
end PersymmetricExtremals.Chains.SineContinuum
