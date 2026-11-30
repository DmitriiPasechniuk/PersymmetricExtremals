import PersymmetricExtremals.Chains.StringMeasure.FreeStringMode

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Real Set
open scoped Topology

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The two transformed exponential solutions use signs 1 and −1. -/
def stringExpSolution (s y : ℝ) : ℝ :=
  let x := (coordinateIso m hm hc).symm y
  exp (s*x) / sqrt (groundProduct m hm x)

/-- The candidate Green function formed from the solutions satisfying the
left and right free-end conditions. Its Wronskian normalization is two. -/
def stringExpGreen (y z : ℝ) : ℝ :=
  stringExpSolution m hm hc 1 (min y z) * stringExpSolution m hm hc (-1) (max y z) / 2

private theorem stringExpSolution_eq (s y : ℝ) :
    stringExpSolution m hm hc s y =
      sqrt (proportionality m hm) * exp (s*(coordinateIso m hm hc).symm y) /
        uMinus m hm ((coordinateIso m hm hc).symm y) := by
  let x := (coordinateIso m hm hc).symm y
  let B := proportionality m hm
  have hB := (normalized_ground_solutions m hm hc).2.2.2.1
  have hu := ((normalized_ground_solutions m hm hc).2.2.1 x).1
  have hU : groundProduct m hm x = uMinus m hm x^2/B :=
    (eq_div_iff hB.ne').2 (by rw [mul_comm]; exact (uMinus_sq_eq m hm hc x).symm)
  change exp (s*x)/sqrt (groundProduct m hm x) = sqrt B*exp (s*x)/uMinus m hm x
  rw [hU,sqrt_div (sq_nonneg _),sqrt_sq hu.le]
  field_simp [hu.ne',(sqrt_pos.2 hB).ne']

theorem stringExpSolution_ode (s : ℝ) (hs : s^2 = 1) :
    (∀ y : ℝ,
      let x := (coordinateIso m hm hc).symm y
      HasDerivAt (stringExpSolution m hm hc s)
        (exp (s*x)*(s*uMinus m hm x-deriv (uMinus m hm) x)/sqrt (proportionality m hm)) y) ∧
    (∀ᵐ y : ℝ, HasDerivAt (deriv (stringExpSolution m hm hc s))
      (coupling m*varpi m hm*stringDensity m hm hc y*stringExpSolution m hm hc s y) y) ∧
    (∀ a b, AbsolutelyContinuousOnInterval (deriv (stringExpSolution m hm hc s)) a b) := by
  let e := coordinateIso m hm hc
  let U := groundProduct m hm
  let u := uMinus m hm
  let B := proportionality m hm
  let b := sqrt B
  have hB : 0 < B := (normalized_ground_solutions m hm hc).2.2.2.1
  have hb : 0 < b := sqrt_pos.2 hB
  have hb₂ : b^2 = B := sq_sqrt hB.le
  have hu (x : ℝ) : 0 < u x := ((normalized_ground_solutions m hm hc).2.2.1 x).1
  have hU (x : ℝ) : U x = u x^2/B :=
    (eq_div_iff hB.ne').2 (by rw [mul_comm]; exact (uMinus_sq_eq m hm hc x).symm)
  obtain ⟨d,hd,hdAC,he⟩ := (normalized_ground_solutions m hm hc).1.derivative
  let f (x : ℝ) := b*exp (s*x)/u x
  let W (x : ℝ) := exp (s*x)*(s*u x-d x)/b
  have hF : stringExpSolution m hm hc s = f ∘ e.symm :=
    funext (stringExpSolution_eq m hm hc s)
  have hExp (x : ℝ) :
      HasDerivAt (fun z : ℝ => exp (s*z)) (exp (s*x)*s) x := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul s).exp
  have hD (y : ℝ) : HasDerivAt (stringExpSolution m hm hc s) (W (e.symm y)) y := by
    rw [hF]
    let x := e.symm y
    have hh := ((hExp x).const_mul b).div (hd x) (hu x).ne'
    apply (hh.comp y (coordinateInverse_hasDerivAt m hm hc y)).congr_deriv
    change ((b*(exp (s*x)*s)*u x - b*exp (s*x)*d x)/u x^2)*U x = W x
    rw [hU]
    unfold W
    field_simp [(hu x).ne',hB.ne',hb.ne']
    rw [← hb₂]
    ring
  have hderiv : deriv (stringExpSolution m hm hc s) = W ∘ e.symm :=
    funext fun y => (hD y).deriv
  refine ⟨?_,?_,?_⟩
  · intro y
    have h := hD y
    unfold W at h
    rw [← (hd (e.symm y)).deriv] at h
    exact h
  · rw [hderiv]
    filter_upwards [(coordinateInverse_quasiMeasurePreserving m hm hc).ae he] with y hy
    let x := e.symm y
    have hW : HasDerivAt W (exp (s*x)*coupling m*m.value x*u x/b) x := by
      apply (((hExp x).mul (((hd x).const_mul s).sub hy)).div_const b).congr_deriv
      change (exp (s*x)*s*(s*u x-d x)+exp (s*x)*(s*d x-(1-coupling m*m.value x)*u x))/b = _
      calc
        _ = exp (s*x)*((s^2-1+coupling m*m.value x)*u x)/b := by ring
        _ = _ := by rw [hs,sub_self,zero_add]; ring
    apply (hW.comp y (coordinateInverse_hasDerivAt m hm hc y)).congr_deriv
    have hρ : stringDensity m hm hc y = m.value x*(U x)^2/varpi m hm :=
      (congrArg (stringDensity m hm hc) (e.apply_symm_apply y).symm).trans
        (stringDensity_at_coordinate m hm hc x)
    rw [hρ,stringExpSolution_eq]
    change (exp (s*x)*coupling m*m.value x*u x/b)*U x =
      coupling m*varpi m hm*(m.value x*(U x)^2/varpi m hm)*(b*exp (s*x)/u x)
    rw [hU]
    field_simp [(hu x).ne',hB.ne',hb.ne',(varpi_pos m hm hc).ne']
    rw [← hb₂]
  · rw [hderiv]
    apply locallyAC_comp_orderIso (coordinateInverse_hasDerivAt m hm hc)
    intro a c
    have huAC : AbsolutelyContinuousOnInterval u a c := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      apply ContDiff.contDiffOn
      rw [contDiff_one_iff_deriv]
      exact ⟨fun x => (hd x).differentiableAt,
        (funext fun x => (hd x).deriv) ▸ locallyAC_continuous hdAC⟩
    have hEAC : AbsolutelyContinuousOnInterval (fun x => exp (s*x)) a c := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      apply ContDiff.contDiffOn
      exact (contDiff_const.mul contDiff_id).exp
    simpa only [W,div_eq_mul_inv,mul_comm _ b⁻¹,Pi.sub_apply] using
      (hEAC.fun_mul ((huAC.const_mul s).sub (hdAC a c))).const_mul b⁻¹

theorem stringExpSolution_left {x : ℝ} (hx : ∀ z < x, m.value z = 0) :
    stringExpSolution m hm hc 1 (coordinate m hm x) = sqrt (proportionality m hm) := by
  let e := coordinateIso m hm hc
  have he : e.symm (coordinate m hm x) = x := e.symm_apply_apply x
  have h := (normalized_ground_solutions m hm hc).2.2.2.2.2.1 x hx
  rw [stringExpSolution_eq,he,one_mul,h,mul_div_cancel_right₀ _ (exp_pos x).ne']

theorem stringExpSolution_right {x : ℝ} (hx : ∀ z > x, m.value z = 0) :
    stringExpSolution m hm hc (-1) (coordinate m hm x) = (sqrt (proportionality m hm))⁻¹ := by
  let e := coordinateIso m hm hc
  let B := proportionality m hm
  let b := sqrt B
  have he : e.symm (coordinate m hm x) = x := e.symm_apply_apply x
  obtain ⟨_,_,_,hB,hU,_,hRight⟩ := normalized_ground_solutions m hm hc
  have hb : 0 < b := sqrt_pos.2 hB
  have hb₂ : b^2 = B := sq_sqrt hB.le
  rw [stringExpSolution_eq,he,neg_one_mul,hU x,hRight x hx]
  change b*exp (-x)/(B*exp (-x)) = b⁻¹
  rw [mul_div_mul_right _ _ (exp_pos (-x)).ne',← hb₂]
  field_simp [hb.ne']

theorem stringExpSolution_wronskian (y : ℝ) :
    stringExpSolution m hm hc 1 y*deriv (stringExpSolution m hm hc (-1)) y -
      deriv (stringExpSolution m hm hc 1) y*stringExpSolution m hm hc (-1) y = -2 := by
  let x := (coordinateIso m hm hc).symm y
  let u := uMinus m hm x
  let d := deriv (uMinus m hm) x
  let b := sqrt (proportionality m hm)
  have hu : 0 < u := ((normalized_ground_solutions m hm hc).2.2.1 x).1
  have hb : 0 < b := sqrt_pos.2 (normalized_ground_solutions m hm hc).2.2.2.1
  have hplus := ((stringExpSolution_ode m hm hc 1 (by norm_num)).1 y).deriv
  have hminus := ((stringExpSolution_ode m hm hc (-1) (by norm_num)).1 y).deriv
  rw [hplus,hminus,stringExpSolution_eq,stringExpSolution_eq]
  simp only [one_mul,neg_one_mul]
  change b*exp x/u*(exp (-x)*(-u-d)/b) -
    exp x*(u-d)/b*(b*exp (-x)/u) = -2
  calc
    _ = -2*(exp x*exp (-x)) := by
      field_simp [hu.ne',hb.ne']
      ring
    _ = -2 := by rw [← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem stringExpGreen_diagonal (y : ℝ) :
    stringExpGreen m hm hc y y = 1/(2*groundProduct m hm ((coordinateIso m hm hc).symm y)) := by
  let x := (coordinateIso m hm hc).symm y
  let U := groundProduct m hm x
  have hU : 0 < U := groundProduct_pos m hm hc x
  unfold stringExpGreen stringExpSolution
  simp only [min_self,max_self,one_mul,neg_one_mul]
  change (exp x/sqrt U)*(exp (-x)/sqrt U)/2 = 1/(2*U)
  rw [div_mul_div_comm,← exp_add,add_neg_cancel,exp_zero,← pow_two,sq_sqrt hU.le,div_div,mul_comm U]

end
end PersymmetricExtremals.Chains.StringMeasure
