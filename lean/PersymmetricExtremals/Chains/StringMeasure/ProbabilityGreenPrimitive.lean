import PersymmetricExtremals.Chains.StringMeasure.ProbabilityCutIntegral
import PersymmetricExtremals.Chains.StringMeasure.StringPrimitiveBounds

namespace PersymmetricExtremals.Chains.StringMeasure

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

/-- The Stieltjes Green equation gives an ordinary primitive in the
probability variable, including when the Stieltjes measure has atoms. -/
theorem probabilityGreen_primitive (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1) {a : ℝ → ℝ} (ha : Integrable a ν) (τ : ℝ)
    (hG : ∀ p ∈ Icc (0:ℝ) 1, a p = τ * ∫ t, (min p t-p*t)*a t ∂ν) :
    let C := τ * ∫ t, (1-t)*a t ∂ν
    ∀ p ∈ Icc (0:ℝ) 1, a p =
      ∫ s in Iic p, (C-τ*∫ t in Iio s, a t ∂ν) ∂unitMeasure := by
  intro C p hp
  obtain ⟨hI,hJ⟩ := integrate_probability_cuts ν hν ha hp
  let A (s : ℝ) := ∫ t in Iio s, a t ∂ν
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
  have he : (∫ t, (min p t-p*t)*a t ∂ν) =
      ∫ t, (p*((1-t)*a t)-max (0:ℝ) (p-t)*a t) ∂ν := by
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    change (min p t-p*t)*a t = p*((1-t)*a t)-max (0:ℝ) (p-t)*a t
    rcases le_total p t with h | h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      ring
  change a p = ∫ s in Iic p, (C-τ*A s) ∂unitMeasure
  rw [hG p hp,he,integral_sub (hL.const_mul p) hR,integral_const_mul,
    integral_sub (integrable_const _) (hI.const_mul τ),setIntegral_const,smul_eq_mul,
    measureReal_def,unitMeasure_Iic_value hp, ENNReal.toReal_ofReal hp.1,integral_const_mul,hJ]
  unfold C
  ring

theorem probabilityGreen_lipschitz (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1) {a : ℝ → ℝ} (ha : Integrable a ν) (τ : ℝ)
    (hG : ∀ p ∈ Icc (0:ℝ) 1, a p = τ * ∫ t, (min p t-p*t)*a t ∂ν) :
    ∃ L : NNReal, LipschitzOnWith L a (Icc 0 1) := by
  let M := 2 * |τ| * (∫ t, ‖a t‖ ∂ν)
  have hM : 0 ≤ M := by
    exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg τ))
      (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨⟨M,hM⟩,LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  have hI (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : Integrable (fun t => (min x t-x*t)*a t) ν := by
    apply ha.bdd_mul (by fun_prop : Continuous (fun t : ℝ => min x t-x*t)).aestronglyMeasurable
    filter_upwards [hν] with t ht
    change |min x t-x*t| ≤ 1
    have h₁ := mul_le_of_le_one_right hx.1 ht.2.le
    have h₂ := mul_le_of_le_one_left ht.1.le hx.2
    have h₃ := (min_le_left x t).trans hx.2
    exact abs_le.mpr ⟨by linarith [le_min h₁ h₂],by linarith [mul_nonneg hx.1 ht.1.le]⟩
  have hbound (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ‖(min p t-p*t)*a t-(min q t-q*t)*a t‖ ≤ (2 * |p-q|)*‖a t‖ := by
    rw [← sub_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [show min p t-p*t-(min q t-q*t) = (min p t-min q t)-(p-q)*t by ring,Real.norm_eq_abs]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    rw [abs_mul,abs_of_nonneg ht.1.le]
    have hmin : |min p t-min q t| ≤ |p-q| := by
      simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (p-q))] using
        abs_min_sub_min_le_max p t q t
    nlinarith [mul_le_of_le_one_right (abs_nonneg (p-q)) ht.2.le]
  rw [Real.dist_eq,Real.dist_eq,hG p hp,hG q hq,← mul_sub,abs_mul,← integral_sub (hI p hp) (hI q hq)]
  have hboundInt : (∫ t, ‖(min p t-p*t)*a t-(min q t-q*t)*a t‖ ∂ν) ≤
      ∫ t, (2 * |p-q|)*‖a t‖ ∂ν := by
    apply integral_mono_ae ((hI p hp).sub (hI q hq)).norm (ha.norm.const_mul _)
    filter_upwards [hν] with t ht using hbound t ht
  rw [integral_const_mul] at hboundInt
  have h := (norm_integral_le_integral_norm
    (μ := ν) (fun t => (min p t-p*t)*a t-(min q t-q*t)*a t)).trans hboundInt
  rw [Real.norm_eq_abs] at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg τ)).trans_eq (by change _ = M*_; unfold M; ring)

end
end PersymmetricExtremals.Chains.StringMeasure
