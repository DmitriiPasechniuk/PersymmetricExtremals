import PersymmetricExtremals.Chains.SineContinuum.LegendreOrthogonality
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Set MeasureTheory Real
open scoped Interval Topology

noncomputable section

private def resolventMoment (n k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, legendre n t / (x-t)^k

/-- Neumann's integral for the real Legendre function of the second kind on `x > 1`. -/
def realLegendreQ (n : ℕ) (x : ℝ) : ℝ := (1/2 : ℝ) * resolventMoment n 1 x

theorem realLegendreQ_formula (n : ℕ) (x : ℝ) :
    realLegendreQ n x = (1/2 : ℝ) * ∫ t in (-1 : ℝ)..1, legendre n t / (x-t) := by
  simp [realLegendreQ, resolventMoment]

private theorem legendre_continuous (n : ℕ) : Continuous (legendre n) :=
  continuous_iff_continuousAt.mpr fun t => (legendre_derivative n t).continuousAt

private theorem legendreFirst_continuous (n : ℕ) : Continuous (legendre₁ n) :=
  continuous_iff_continuousAt.mpr fun t => (legendre₁_derivative n t).continuousAt

private theorem moment_continuousOn (n k : ℕ) {x : ℝ} (hx : 1 < x) :
    ContinuousOn (fun t => legendre n t / (x-t)^k) (Icc (-1 : ℝ) 1) :=
  (legendre_continuous n).continuousOn.div (by fun_prop) fun t ht =>
    pow_ne_zero _ (sub_pos.mpr (ht.2.trans_lt hx)).ne'

private theorem moment_integrable (n k : ℕ) {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t => legendre n t / (x-t)^k) volume (-1 : ℝ) 1 :=
  (moment_continuousOn n k hx).intervalIntegrable_of_Icc (by norm_num)

private theorem moment_integrand_derivative (n k : ℕ) {x t : ℝ} (hxt : t < x) :
    HasDerivAt (fun y => legendre n t / (y-t)^k) (-(k:ℝ) * (legendre n t / (x-t)^(k+1))) x := by
  have h := ((hasDerivAt_zpow (-(k:ℤ)) (x-t) (Or.inl (sub_pos.mpr hxt).ne')).comp x
    ((hasDerivAt_id x).sub_const t)).const_mul (legendre n t)
  have he : -(k:ℤ)-1 = -((k+1 : ℕ) : ℤ) := by push_cast; ring
  simp only [he, Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, id_eq, mul_one] at h
  convert h using 1
  · funext y
    simp [div_eq_mul_inv]
  · ring

private theorem moment_hasDerivAt (n k : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (resolventMoment n k) (-(k:ℝ) * resolventMoment n (k+1) x) x := by
  let d : ℝ := (x-1)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hs : Ioi (1+d) ∈ 𝓝 x := Ioi_mem_nhds (by dsimp [d]; linarith)
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => legendre n t / (y-t)^k)
    (F' := fun y t => -(k:ℝ) * (legendre n t / (y-t)^(k+1)))
    (bound := fun t => (k:ℝ) * |legendre n t| / d^(k+1))
    (a := (-1 : ℝ)) (b := 1) (μ := volume) hs
  have hglobal (e : ℕ) (y : ℝ) : Measurable (fun t => legendre n t / (y-t)^e) :=
    (legendre_continuous n).measurable.div (by fun_prop)
  have H' := H
    (Filter.Eventually.of_forall fun y => (hglobal k y).aestronglyMeasurable)
    (moment_integrable n k hx)
    ((measurable_const.mul (hglobal (k+1) x)).aestronglyMeasurable :
      AEStronglyMeasurable (fun t => -(k:ℝ) * (legendre n t / (x-t)^(k+1)))
        (volume.restrict (uIoc (-1 : ℝ) 1)))
  have hb : ∀ᵐ t ∂volume, t ∈ uIoc (-1 : ℝ) 1 →
      ∀ y ∈ Ioi (1+d), ‖-(k:ℝ) * (legendre n t / (y-t)^(k+1))‖ ≤
        (k:ℝ) * |legendre n t| / d^(k+1) := by
    refine Filter.Eventually.of_forall fun t ht y hy => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hy' : d ≤ y-t := by linarith [mem_Ioi.mp hy, ht.2]
    have hp := lt_of_lt_of_le hd hy'
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k),
      abs_div, abs_of_pos (pow_pos hp _)]
    have H := div_le_div_of_nonneg_left (abs_nonneg (legendre n t))
      (pow_pos hd (k+1)) (pow_le_pow_left₀ hd.le hy' (k+1))
    exact (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg k)).trans_eq (by ring)
  have hi : IntervalIntegrable (fun t => (k:ℝ) * |legendre n t| / d^(k+1))
      volume (-1 : ℝ) 1 :=
    (((legendre_continuous n).abs.const_mul (k:ℝ)).div_const _).intervalIntegrable _ _
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (-1 : ℝ) 1 →
      ∀ y ∈ Ioi (1+d), HasDerivAt (fun z => legendre n t / (z-t)^k)
        (-(k:ℝ) * (legendre n t / (y-t)^(k+1))) y := by
    refine Filter.Eventually.of_forall fun t ht y hy => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    exact moment_integrand_derivative n k (by linarith [mem_Ioi.mp hy, ht.2])
  have h := (H' hb hi hdiff).2
  unfold resolventMoment
  rw [← intervalIntegral.integral_const_mul]
  exact h

theorem realLegendreQ_hasDerivAt (n : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (realLegendreQ n) (-(1/2 : ℝ) * resolventMoment n 2 x) x := by
  have h : HasDerivAt (realLegendreQ n) _ x := (moment_hasDerivAt n 1 hx).const_mul (1/2 : ℝ)
  convert h using 1
  norm_num

theorem realLegendreQ_hasDerivAt_deriv (n : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (deriv (realLegendreQ n)) (resolventMoment n 3 x) x := by
  have h := (moment_hasDerivAt n 2 hx).const_mul (-(1/2 : ℝ))
  have E : deriv (realLegendreQ n) =ᶠ[𝓝 x] fun y => -(1/2 : ℝ) * resolventMoment n 2 y :=
    (show ∀ᶠ y in 𝓝 x, 1 < y from Ioi_mem_nhds hx).mono
      (fun _ hy => (realLegendreQ_hasDerivAt n hy).deriv)
  convert h.congr_of_eventuallyEq E using 1
  change resolventMoment n 3 x = -(1/2 : ℝ) * (-(2 : ℝ) * resolventMoment n 3 x)
  ring

/-- The real Neumann integral satisfies Legendre's equation on `x > 1`. -/
theorem realLegendreQ_ode (n : ℕ) {x : ℝ} (hx : 1 < x) :
    (1-x^2)*deriv (deriv (realLegendreQ n)) x -
      2*x*deriv (realLegendreQ n) x + (n:ℝ)*(n+1)*realLegendreQ n x = 0 := by
  let c : ℝ := (n:ℝ) * (n+1)
  let F (t : ℝ) := (1-t^2)/(x-t)^2
  let F' (t : ℝ) := -2*t/(x-t)^2 + 2*(1-t^2)/(x-t)^3
  let K (t : ℝ) := 1/(x-t)
  let Pflux (t : ℝ) := (1-t^2) * legendre₁ n t
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hcc : [[(-1 : ℝ),1]] = Icc (-1 : ℝ) 1 := uIcc_of_le hab
  have hden (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : x-t ≠ 0 :=
    (sub_pos.mpr (ht.2.trans_lt hx)).ne'
  have interior (t : ℝ) (ht : t ∈ Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1)) :
      t ∈ Icc (-1 : ℝ) 1 := by
    simp only [min_eq_left hab, max_eq_right hab] at ht
    exact Ioo_subset_Icc_self ht
  have hpow (k : ℕ) : ContinuousOn (fun t : ℝ => (x-t)^k) (Icc (-1 : ℝ) 1) := by
    fun_prop
  have hF : ContinuousOn F (Icc (-1 : ℝ) 1) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => 1-t^2) (Icc (-1 : ℝ) 1)).div (hpow 2)
      (fun t ht => pow_ne_zero 2 (hden t ht))
  have hF' : ContinuousOn F' (Icc (-1 : ℝ) 1) := by
    unfold F'
    apply ContinuousOn.add
    · exact (by fun_prop : ContinuousOn (fun t : ℝ => -2*t) (Icc (-1 : ℝ) 1)).div (hpow 2)
        (fun t ht => pow_ne_zero 2 (hden t ht))
    · exact (by fun_prop : ContinuousOn (fun t : ℝ => 2*(1-t^2)) (Icc (-1 : ℝ) 1)).div (hpow 3)
        (fun t ht => pow_ne_zero 3 (hden t ht))
  have hK : ContinuousOn K (Icc (-1 : ℝ) 1) :=
    continuousOn_const.div (by fun_prop) hden
  have hK' : ContinuousOn (fun t : ℝ => 1/(x-t)^2) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.div (hpow 2) (fun t ht => pow_ne_zero 2 (hden t ht))
  have hpflux : ContinuousOn Pflux (Icc (-1 : ℝ) 1) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => 1-t^2) (Icc (-1 : ℝ) 1)).mul
      (legendreFirst_continuous n).continuousOn
  have hdF (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : HasDerivAt F (F' t) t := by
    have h := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).div
      (((hasDerivAt_const t x).sub (hasDerivAt_id t)).pow 2) (pow_ne_zero 2 (hden t ht))
    have hh : HasDerivAt F _ t := h
    convert hh using 1
    unfold F'
    simp only [Pi.pow_apply, id_eq]
    norm_num
    field_simp [hden t ht]
  have hdK (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : HasDerivAt K (1/(x-t)^2) t := by
    have h := (hasDerivAt_const t (1:ℝ)).div
      ((hasDerivAt_const t x).sub (hasDerivAt_id t)) (hden t ht)
    have hh : HasDerivAt K _ t := h
    simpa using hh
  have hdP (t : ℝ) : HasDerivAt Pflux (-c * legendre n t) t := by
    have h := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).mul (legendre₁_derivative n t)
    have hh : HasDerivAt Pflux _ t := h
    convert hh using 1
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    norm_num
    dsimp [c]
    linear_combination -(legendre_ode n t)
  have IBP₁ : (∫ t in (-1 : ℝ)..1, legendre n t * F' t) =
      -(∫ t in (-1 : ℝ)..1, legendre₁ n t * F t) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rw [hcc]; exact (legendre_continuous n).continuousOn)
      (by rw [hcc]; exact hF)
      (fun t _ => legendre_derivative n t)
      (fun t ht => hdF t (interior t ht))
      ((legendreFirst_continuous n).intervalIntegrable _ _)
      (hF'.intervalIntegrable_of_Icc hab)
    simpa [F] using h
  have IBP₂ : (∫ t in (-1 : ℝ)..1, Pflux t * (1/(x-t)^2)) =
      c * resolventMoment n 1 x := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rw [hcc]; exact hpflux)
      (by rw [hcc]; exact hK)
      (fun t _ => hdP t)
      (fun t ht => hdK t (interior t ht))
      (((legendre_continuous n).const_mul (-c)).intervalIntegrable _ _)
      (hK'.intervalIntegrable_of_Icc hab)
    have hKint : (∫ t in (-1 : ℝ)..1, -c * legendre n t * K t) =
        -c * resolventMoment n 1 x := by
      calc
        _ = ∫ t in (-1 : ℝ)..1, -c * (legendre n t / (x-t)^1) := by
          apply intervalIntegral.integral_congr
          intro t _
          change -c * legendre n t * (1/(x-t)) = -c * (legendre n t / (x-t)^1)
          rw [pow_one]
          ring
        _ = _ := intervalIntegral.integral_const_mul _ _
    rw [hKint] at h
    simpa [Pflux] using h
  have hPtag : (∫ t in (-1 : ℝ)..1, legendre₁ n t * F t) =
      ∫ t in (-1 : ℝ)..1, Pflux t * (1/(x-t)^2) := by
    apply intervalIntegral.integral_congr
    intro t _
    unfold F Pflux
    ring
  have integrand (t : ℝ) (ht : t ∈ [[(-1:ℝ),1]]) :
      legendre n t * F' t =
        (2*x) * (legendre n t / (x-t)^2) - (2*(x^2-1)) * (legendre n t/(x-t)^3) := by
    rw [hcc] at ht
    unfold F'
    field_simp [hden t ht]
    ring
  have hFtag : (∫ t in (-1 : ℝ)..1, legendre n t * F' t) =
      (2*x) * resolventMoment n 2 x - (2*(x^2-1)) * resolventMoment n 3 x := by
    rw [intervalIntegral.integral_congr integrand,
      intervalIntegral.integral_sub ((moment_integrable n 2 hx).const_mul _)
        ((moment_integrable n 3 hx).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hFtag, hPtag, IBP₂] at IBP₁
  rw [(realLegendreQ_hasDerivAt_deriv n hx).deriv, (realLegendreQ_hasDerivAt n hx).deriv, realLegendreQ]
  dsimp [c] at IBP₁
  linear_combination (1/2 : ℝ) * IBP₁


end
end PersymmetricExtremals.Chains.SineContinuum
