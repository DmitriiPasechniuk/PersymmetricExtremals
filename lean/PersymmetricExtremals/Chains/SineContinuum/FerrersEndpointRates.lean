import PersymmetricExtremals.Chains.SineContinuum.FerrersBiorthogonality
import PersymmetricExtremals.Chains.SineContinuum.SpatialFerrersReflection
import Mathlib.Analysis.Calculus.MeanValue

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Polynomial

noncomputable section

private theorem endpoint_legendre_rate (n : ℕ) :
    ∃ C≥0, ∀ t : ℝ, |legendre n (cos t)-1|≤C*t^2 := by
  have hCont : Continuous (legendre₁ n) :=
    continuous_iff_continuousAt.2 fun x => (legendre₁_derivative n x).continuousAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hCont.continuousOn : ContinuousOn (legendre₁ n) (Icc (-1:ℝ) 1))
  let A := max 1 C
  have hA : 0≤A := zero_le_one.trans (le_max_left _ _)
  have hn : legendre n 1=1 := by simp [legendre,← coeff_zero_eq_eval_zero,shifted_coeff]
  refine ⟨A/2,by positivity,?_⟩
  intro t
  have hcos : cos t∈Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _,cos_le_one _⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := legendre n) (f' := legendre₁ n) (C := A)
    (fun x _ => (legendre_derivative n x).hasDerivWithinAt)
    (fun x hx => (hC x hx).trans (le_max_right _ _))
    (convex_Icc _ _) (by constructor <;> norm_num : (1:ℝ)∈Icc (-1:ℝ) 1) hcos
  rw [hn,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (cos_le_one t)),
    neg_sub] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (show 1-cos t≤t^2/2 by
    linarith only [one_sub_sq_div_two_le_cos (x := t)]) hA).trans_eq (by ring))

private theorem endpoint_trig {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    (5/6:ℝ)*t≤sin t ∧ sin t≤t ∧ 1/2≤cos t ∧ cos t<1 := by
  have h₂ : t^2≤1 := by simpa using pow_le_pow_left₀ ht.1.le ht.2 2
  have htπ : t<π := ht.2.trans_lt (by linarith [pi_gt_three])
  have hsl : 0<sin t := sin_pos_of_pos_of_lt_pi ht.1 htπ
  refine ⟨?_,sin_le ht.1.le,?_,?_⟩
  · nlinarith only [sin_ge_sub_cube ht.1.le,mul_nonneg ht.1.le (sub_nonneg.mpr h₂)]
  · linarith only [one_sub_sq_div_two_le_cos (x := t),h₂]
  · nlinarith only [sin_sq_add_cos_sq t,sq_pos_of_pos hsl,cos_le_one t]

private theorem endpoint_sqrt_sine {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    let a := sqrt (sin t)/sqrt t
    0≤a ∧ a≤1 ∧ |a-1|≤t^2/6 := by
  intro a
  have hData := endpoint_trig ht
  have hst : 0≤sin t := (mul_nonneg (by norm_num : (0:ℝ)≤5/6) ht.1.le).trans hData.1
  have ha₀ : 0≤a := by unfold a; positivity
  have ha₁ : a≤1 := (div_le_one (sqrt_pos.mpr ht.1)).2 (sqrt_le_sqrt hData.2.1)
  refine ⟨ha₀,ha₁,?_⟩
  have he : a^2=sin t/t := by unfold a; rw [div_pow,sq_sqrt hst,sq_sqrt ht.1.le]
  rw [abs_of_nonpos (sub_nonpos.mpr ha₁)]
  have hq : 1-a^2≤t^2/6 := by
    rw [he]
    have h := (le_div_iff₀ ht.1).2 (show (1-t^2/6)*t≤sin t by
      nlinarith only [sin_ge_sub_cube ht.1.le])
    linarith only [h]
  nlinarith only [hq,mul_nonneg ha₀ (sub_nonneg.mpr ha₁)]

/-- The first real-angle mode has the stated relative error of order `t²`. -/
theorem ferrersFirstAngle_endpoint_rate (n : ℕ) :
    ∃ C≥0, ∀ t∈Ioc (0:ℝ) 1, |ferrersFirstAngle n t/sqrt t-1|≤C*t^2 := by
  obtain ⟨A,hA,h⟩ := endpoint_legendre_rate n
  refine ⟨A+1/6,by positivity,?_⟩
  intro t ht
  let a := sqrt (sin t)/sqrt t
  obtain ⟨ha₀,ha₁,ha⟩ := endpoint_sqrt_sine ht
  change |(sqrt (sin t)*legendre n (cos t))/sqrt t-1|≤_
  rw [show (sqrt (sin t)*legendre n (cos t))/sqrt t-1 =
    a*(legendre n (cos t)-1)+(a-1) by unfold a; ring]
  calc
    _ ≤ |a*(legendre n (cos t)-1)|+|a-1| := abs_add_le _ _
    _ ≤ A*t^2+t^2/6 := by
      rw [abs_mul,abs_of_nonneg ha₀]
      exact add_le_add ((mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)).trans
        (by simpa only [one_mul] using h t)) ha
    _ = _ := by ring

private theorem endpoint_ferrers_log {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    |(1/2)*log ((1+cos t)/(1-cos t))-log (2/t)|≤1 := by
  obtain ⟨hSL,hSU,hCL,hCU⟩ := endpoint_trig ht
  have hs : 0<sin t := (mul_pos (by norm_num : (0:ℝ)<5/6) ht.1).trans_le hSL
  have hC : 0<1+cos t := by linarith
  have hD : 0<1-cos t := by linarith
  let r := (1+cos t)/sin t
  let q := t*(1+cos t)/(2*sin t)
  have hr : 0<r := div_pos hC hs
  have hq : 0<q := div_pos (mul_pos ht.1 hC) (by positivity)
  have hSq : (1+cos t)/(1-cos t)=r^2 := by
    unfold r
    field_simp [hs.ne',hD.ne']
    linear_combination sin_sq_add_cos_sq t
  have hQ : r/(2/t)=q := by unfold r q; field_simp [ht.1.ne',hs.ne']
  have h₀ : (3/4:ℝ)≤q := (le_div_iff₀ (by positivity : 0<2*sin t)).2 (by
    have h := mul_le_mul_of_nonneg_left hCL ht.1.le
    linarith only [h,hSU])
  have h₁ : q≤6/5 := (div_le_iff₀ (by positivity : 0<2*sin t)).2 (by
    have h := mul_le_mul_of_nonneg_left (cos_le_one t) ht.1.le
    linarith only [h,hSL])
  have hLog := log_le_sub_one_of_pos hq
  have hIn := log_le_sub_one_of_pos (inv_pos.mpr hq)
  have hI : q⁻¹≤4/3 := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3/4) h₀
  rw [log_inv] at hIn
  have he : (1/2:ℝ)*((↑(2:ℕ):ℝ)*log r)=log r := by push_cast; ring
  rw [hSq,log_pow,he,← log_div hr.ne' (div_pos (by norm_num) ht.1).ne',hQ]
  exact abs_le.2 ⟨by linarith only [hIn,hI],by linarith only [hLog,h₁]⟩

/-- The second real-angle mode differs from `√t log(2/t)` by at most a
  constant times `√t` at the left endpoint. -/
theorem ferrersSecondAngle_endpoint_rate (n : ℕ) :
    ∃ C≥0, ∀ t∈Ioc (0:ℝ) 1,
      |ferrersSecondAngle n t/sqrt t-log (2/t)|≤C := by
  obtain ⟨A,hA,hAngle⟩ := ferrersFirstAngle_endpoint_rate n
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((legendreLogRemainder n).continuous.continuousOn :
      ContinuousOn (fun x => (legendreLogRemainder n).eval x) (Icc (-1:ℝ) 1))
  let C := A*(log 2+2)+1+max B 0
  refine ⟨C,by unfold C; positivity,?_⟩
  intro t ht
  let a := sqrt (sin t)/sqrt t
  let y := ferrersFirstAngle n t/sqrt t
  let W := (legendreLogRemainder n).eval (cos t)
  let L := (1/2)*log ((1+cos t)/(1-cos t))
  let K := log (2/t)
  have hW : |W|≤B := by
    simpa only [W,Real.norm_eq_abs] using hB (cos t) ⟨neg_one_le_cos _,cos_le_one _⟩
  have hB' : |W|≤max B 0 := hW.trans (le_max_left _ _)
  have hLog : |L-K|≤1 := endpoint_ferrers_log ht
  have hK : 0≤K := log_nonneg ((le_div_iff₀ ht.1).2 (by linarith [ht.2]))
  have hL : |L|≤log 2+|log t|+1 := by
    rw [show L=(L-K)+K by ring]
    have he : K=log 2+|log t| := by
      unfold K
      rw [log_div (by norm_num) ht.1.ne',abs_of_nonpos (log_nonpos ht.1.le ht.2)]
      ring
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hK]; linarith only [hLog,he])
  have htsq : t^2≤1 := by simpa using pow_le_pow_left₀ ht.1.le ht.2 2
  have hLogt : t^2*|log t|≤1 := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr ht.1)
    rw [log_inv] at h
    have hz := mul_le_mul_of_nonneg_left (show |log t|≤t⁻¹ by
      rw [abs_of_nonpos (log_nonpos ht.1.le ht.2)]; linarith only [h]) (sq_nonneg t)
    rw [show t^2*t⁻¹=t by field_simp [ht.1.ne'] ] at hz
    exact hz.trans ht.2
  have htl : t^2*|L|≤log 2+2 := by
    have hb := mul_le_mul_of_nonneg_left hL (sq_nonneg t)
    have hc := mul_le_mul_of_nonneg_right htsq (by positivity : 0≤log 2+1)
    nlinarith only [hb,hc,hLogt]
  obtain ⟨ha₀,ha₁,_⟩ := endpoint_sqrt_sine ht
  have he : ferrersSecondAngle n t/sqrt t-K=(y-1)*L+(L-K)-a*W := by
    change (sqrt (sin t)*ferrersLegendreQ n (cos t))/sqrt t-K=
      (sqrt (sin t)*legendre n (cos t)/sqrt t-1)*L+(L-K)-a*W
    unfold a L W ferrersLegendreQ
    ring
  rw [he]
  calc
    _ ≤ |(y-1)*L+(L-K)|+|a*W| := abs_sub _ _
    _ ≤ |(y-1)*L|+|L-K|+|a*W| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ A*(log 2+2)+1+max B 0 := by
      rw [abs_mul (y-1) L,abs_mul a W,abs_of_nonneg (show 0≤a from ha₀)]
      refine add_le_add (add_le_add ?_ hLog)
        ((mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)).trans (by simpa only [one_mul] using hB'))
      calc
        _ ≤ (A*t^2)*|L| := mul_le_mul_of_nonneg_right (hAngle t ht) (abs_nonneg _)
        _ = A*(t^2*|L|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htl hA

theorem ferrersAngle_endpoint_reflection (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    ferrersFirstAngle n (π-t)=(-1:ℝ)^n*ferrersFirstAngle n t ∧
    ferrersSecondAngle n (π-t)=(-1:ℝ)^(n+1)*ferrersSecondAngle n t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hc : cos t∈Ioo (-1:ℝ) 1 := by
    constructor <;> nlinarith [sin_sq_add_cos_sq t,sq_pos_of_pos hs]
  constructor
  · change sqrt (sin (π-t))*legendre n (cos (π-t)) =
      (-1:ℝ)^n*(sqrt (sin t)*legendre n (cos t))
    rw [sin_pi_sub,cos_pi_sub,legendre_neg]
    ring
  · change sqrt (sin (π-t))*ferrersLegendreQ n (cos (π-t)) =
      (-1:ℝ)^(n+1)*(sqrt (sin t)*ferrersLegendreQ n (cos t))
    rw [sin_pi_sub,cos_pi_sub,spatialFerrersQ_reflect n hc]
    ring

end
end PersymmetricExtremals.Chains.SineContinuum
