import PersymmetricExtremals.Chains.StringMeasure.FreeStringMode
import PersymmetricExtremals.Chains.StringMeasure.QuantileDerivative

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState Sobolev MeasureTheory ProbabilityTheory Filter Set
open scoped Interval

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

theorem freeString_derivative_increment {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) (a b : ℝ) :
    deriv f b-deriv f a = -τ * ∫ x in a..b, stringDensity m hm hc x*f x := by
  rw [← locallyAC_integral_eq_sub hf.locallyAC hf.equation a b,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

private theorem freeString_slope_eq_on_zero_interval {τ : ℝ} {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ x ∈ Ioo a b, stringDensity m hm hc x = 0) : deriv f b = deriv f a := by
  have hi : (∫ x in a..b, stringDensity m hm hc x*f x) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume b] with x hxb hx
    rw [uIoc_of_le hab] at hx
    rw [hz x ⟨hx.1,hx.2.lt_of_ne hxb⟩,zero_mul]
  have h := freeString_derivative_increment m hm hc hf a b
  rwa [hi,mul_zero,sub_eq_zero] at h

private theorem affine_ray_slope_zero {f : ℝ → ℝ} (hb : Bornology.IsBounded (range f))
    {x d : ℝ} (σ : ℝ) (h : ∀ r ≥ (0:ℝ), f (x+σ*r)-f x = d*r) : d = 0 := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hb
  have ha (t : ℝ) : |f t| ≤ M := by
    simpa only [Metric.mem_closedBall, Real.dist_eq,sub_zero] using hM (mem_range_self t)
  have hM' : 0 ≤ M := (abs_nonneg (f x)).trans (ha x)
  by_contra hd
  have hdp : 0 < |d| := abs_pos.mpr hd
  let r := (2*M+1)/|d|
  have hr : 0 < r := div_pos (by linarith) hdp
  have H := (abs_sub (f (x+σ*r)) (f x)).trans (add_le_add (ha (x+σ*r)) (ha x))
  rw [h _ hr.le,abs_mul,abs_of_pos hr] at H
  have hval : |d| * r = 2*M+1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hdp.ne'
  linarith

/-- The derivative vanishes at every point lying to the left or right of
the support of the string density. -/
theorem freeString_free_slopes {τ : ℝ} {f : ℝ → ℝ} (hf : FreeStringMode m hm hc τ f)
    (y : ℝ) :
    ((∀ x < y, stringDensity m hm hc x = 0) → deriv f y = 0) ∧
    ((∀ x > y, stringDensity m hm hc x = 0) → deriv f y = 0) := by
  constructor
  · intro h
    have he (x : ℝ) (hx : x ≤ y) : deriv f x = deriv f y :=
      (freeString_slope_eq_on_zero_interval m hm hc hf hx (fun s hs => h s hs.2)).symm
    have hl : ∀ r ≥ (0:ℝ), f (y+(-1:ℝ)*r)-f y = -(deriv f y)*r := by
      intro r hr
      let x := y-r
      have hxy : x ≤ y := sub_le_self _ hr
      have ha (s : ℝ) (hs : s ∈ uIcc x y) : HasDerivAt f (deriv f y) s := by
        rw [uIcc_of_le hxy] at hs
        simpa only [he s hs.2] using (hf.differentiable s).hasDerivAt
      have H := intervalIntegral.integral_eq_sub_of_hasDerivAt ha
        (intervalIntegrable_const (c := deriv f y))
      rw [intervalIntegral.integral_const,smul_eq_mul] at H
      change _ = f y-f x at H
      change f (y+(-1:ℝ)*r)-f y = _
      rw [show y+(-1:ℝ)*r = x by dsimp [x]; ring]
      dsimp [x] at H
      linarith
    exact neg_eq_zero.mp (affine_ray_slope_zero hf.bounded (-1) hl)
  · intro h
    have he (x : ℝ) (hx : y ≤ x) : deriv f x = deriv f y :=
      freeString_slope_eq_on_zero_interval m hm hc hf hx (fun s hs => h s hs.1)
    apply affine_ray_slope_zero hf.bounded 1
    intro r hr
    let x := y+r
    have hxy : y ≤ x := le_add_of_nonneg_right hr
    have ha (s : ℝ) (hs : s ∈ uIcc y x) : HasDerivAt f (deriv f y) s := by
      rw [uIcc_of_le hxy] at hs
      simpa only [he s hs.1] using (hf.differentiable s).hasDerivAt
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt ha
      (intervalIntegrable_const (c := deriv f y))
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    simpa only [x,add_sub_cancel_left,one_mul,mul_comm (deriv f y) r] using H.symm

/-- The primitive of the pulled-back solution on unit probability. -/
def stringQuantilePrimitive (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ s in Iic p, f (stringQuantile m hm hc s) ∂unitMeasure

/-- Integrating to a mass cut in quantile coordinates agrees with integrating
the density up to the corresponding point. -/
theorem stringQuantilePrimitive_at_cdf (f : ℝ → ℝ) (hf : Continuous f) (y : ℝ) :
    stringQuantilePrimitive m hm hc f (cdf (stringMeasure m hm hc) y) =
      ∫ x in Iic y, stringDensity m hm hc x*f x := by
  let μ := stringMeasure m hm hc
  let Y := stringQuantile m hm hc
  let p := cdf μ y
  let g : ℝ → ℝ := (Iic y).indicator f
  have hg : Measurable g := hf.measurable.indicator measurableSet_Iic
  have hmap : unitMeasure.map Y = μ := quantile_map_volume
  calc
    _ = ∫ s, (Iic p).indicator (f ∘ Y) s ∂unitMeasure :=
      (integral_indicator measurableSet_Iic).symm
    _ = ∫ s, g (Y s) ∂unitMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have he : Y s ≤ y ↔ s ≤ p := quantile_le_iff hs
      simp only [g,indicator_apply,mem_Iic,Function.comp_apply,he]
    _ = ∫ z, g z ∂μ := by
      rw [← hmap]
      exact (integral_map quantile_aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ z in Iic y, f z ∂μ := integral_indicator measurableSet_Iic
    _ = _ := by
      change (∫ z in Iic y, f z ∂volume.withDensity
        (fun z => ENNReal.ofReal (stringDensity m hm hc z))) = _
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
        (stringDensity_measurable m hm hc).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Iic]
      apply setIntegral_congr_fun measurableSet_Iic
      intro x _
      change (ENNReal.ofReal (stringDensity m hm hc x)).toReal • f x =
        stringDensity m hm hc x*f x
      rw [ENNReal.toReal_ofReal (stringDensity_nonneg m hm hc x),smul_eq_mul]

/-- A free mode has derivative equal to its integrated mass, multiplied
by the negative string level. The formula applies on plateaus as well. -/
theorem freeString_derivative_cumulative {τ : ℝ} {f : ℝ → ℝ} (hf : FreeStringMode m hm hc τ f)
    (y : ℝ) :
    deriv f y = -τ * stringQuantilePrimitive m hm hc f (cdf (stringMeasure m hm hc) y) := by
  obtain ⟨A,hA⟩ := (stringDensity_compact m hm hc).bddBelow
  let a := min A y - 1
  have hay : a ≤ y := (sub_le_self _ zero_le_one).trans (min_le_right _ _)
  have ha₀ (x : ℝ) (hx : x ≤ a) : stringDensity m hm hc x = 0 := by
    by_contra hn
    have H := hA (subset_tsupport _ hn)
    have hAx : x < A := hx.trans_lt ((sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _))
    exact hAx.not_ge H
  have hd := (freeString_free_slopes m hm hc hf a).1 (fun x hx => ha₀ x hx.le)
  have hI : (∫ x in a..y, stringDensity m hm hc x*f x) =
      ∫ x in Iic y, stringDensity m hm hc x*f x := by
    rw [intervalIntegral.integral_of_le hay,← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ≤ a
    · simp [indicator_apply,ha₀ x hx]
    · have hax : a < x := lt_of_not_ge hx
      simp only [indicator_apply,mem_Ioc,hax,true_and,mem_Iic]
  have h := freeString_derivative_increment m hm hc hf a y
  simpa only [hd,sub_zero,hI,stringQuantilePrimitive_at_cdf m hm hc f hf.differentiable.continuous] using h

end
end PersymmetricExtremals.Chains.StringMeasure
