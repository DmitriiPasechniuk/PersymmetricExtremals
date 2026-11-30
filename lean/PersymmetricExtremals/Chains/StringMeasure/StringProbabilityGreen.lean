import PersymmetricExtremals.Chains.StringMeasure.StringQuantileEquation
import PersymmetricExtremals.Chains.StringMeasure.ProbabilityCutIntegral

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- The primitive of a nonzero-level mode satisfies the integral equation
of the Dirichlet Green kernel on the probability interval. -/
theorem freeString_probability_Green {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ}
    (hf : FreeStringMode m hm hc τ f) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    stringQuantilePrimitive m hm hc f p =
      τ * ∫ t, (min p t - p*t) * stringQuantilePrimitive m hm hc f t
        ∂quantileMeasure (stringMeasure m hm hc) := by
  let a := stringQuantilePrimitive m hm hc f
  let Y := stringQuantile m hm hc
  let ν := quantileMeasure (stringMeasure m hm hc)
  let := stringQuantileMeasure_finite m hm hc
  have hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have ha : Integrable a ν := freeString_primitive_integrable_stieltjes m hm hc hτ hf
  obtain ⟨C,hC⟩ := freeString_quantile_slope_formula m hm hc hτ hf
  let A (s : ℝ) := ∫ t in Iio s, a t ∂ν
  have hCalc (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      a q = q*C - τ * ∫ t, max (0:ℝ) (q-t)*a t ∂ν := by
    obtain ⟨hI,hJ⟩ := integrate_probability_cuts ν hν ha hq
    have hEq : (fun s => f (Y s)) =ᵐ[unitMeasure] fun s => C-τ*A s := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact hC s hs
    have hEq' := (Measure.restrict_le_self (μ := unitMeasure) (s := Iic q)).absolutelyContinuous.ae_le hEq
    calc
      a q = ∫ s in Iic q, C-τ*A s ∂unitMeasure := integral_congr_ae hEq'
      _ = q*C-τ*∫ s in Iic q, A s ∂unitMeasure := by
        rw [integral_sub (integrable_const _) (hI.const_mul τ),
          setIntegral_const,smul_eq_mul,measureReal_def,unitMeasure_Iic_value hq,
          ENNReal.toReal_ofReal hq.1,integral_const_mul]
      _ = _ := by rw [hJ]
  have h1 := hCalc 1 ⟨zero_le_one,le_rfl⟩
  have hConst : C = τ*∫ t, (1-t)*a t ∂ν := by
    have hMax : (∫ t, max (0:ℝ) (1-t)*a t ∂ν) = ∫ t, (1-t)*a t ∂ν := by
      apply integral_congr_ae
      filter_upwards [hν] with t ht
      rw [max_eq_right (sub_nonneg.mpr ht.2.le)]
    have ha₁ : a 1 = 0 := freeString_primitive_one m hm hc hτ hf
    rw [ha₁,one_mul] at h1
    rw [hMax] at h1
    exact sub_eq_zero.mp h1.symm
  have hL : Integrable (fun t => (1-t)*a t) ν := by
    apply ha.bdd_mul (by fun_prop : Continuous (fun t : ℝ => 1-t)).aestronglyMeasurable
    filter_upwards [hν] with t ht
    change ‖1-t‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
    linarith [ht.1]
  have hR : Integrable (fun t => max (0:ℝ) (p-t)*a t) ν := by
    apply ha.bdd_mul (by fun_prop : Continuous (fun t : ℝ => max 0 (p-t))).aestronglyMeasurable
    filter_upwards [hν] with t ht
    change ‖max (0:ℝ) (p-t)‖ ≤ 1
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [hp.2,ht.1])
  calc
    a p = τ*((∫ t, p*((1-t)*a t) ∂ν)-(∫ t, max (0:ℝ) (p-t)*a t ∂ν)) := by
      rw [hCalc p hp,hConst,integral_const_mul]
      ring
    _ = _ := by
      rw [← integral_sub (hL.const_mul p) hR]
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      change p*((1-t)*a t)-max (0:ℝ) (p-t)*a t = (min p t-p*t)*a t
      rcases le_total p t with h | h
      · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h]
        ring
      · rw [max_eq_right (sub_nonneg.mpr h),min_eq_right h]
        ring

end
end PersymmetricExtremals.Chains.StringMeasure
