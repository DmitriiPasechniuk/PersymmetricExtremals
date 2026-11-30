import PersymmetricExtremals.Chains.StringMeasure.Quantile
import Mathlib.MeasureTheory.Function.L2Space

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory Real
open scoped InnerProductSpace

noncomputable section

def bridgeWeight (s : ℝ) : ℝ := sqrt (s * (1-s))

def bridgeKernel (s t : ℝ) : ℝ := (min s t - s*t)/(bridgeWeight s * bridgeWeight t)

def bridgeTest (p s : ℝ) : ℝ :=
  (s - (Iio s).indicator (fun _ => (1 : ℝ)) p)/bridgeWeight s

theorem bridgeWeight_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < bridgeWeight s :=
  sqrt_pos.2 (mul_pos hs.1 (sub_pos.2 hs.2))

private theorem unitMeasure_Iio {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    unitMeasure (Iio s) = ENNReal.ofReal s := by
  rw [unitMeasure, Measure.restrict_apply measurableSet_Iio,
    show Iio s ∩ Ioo (0 : ℝ) 1 = Ioo 0 s from by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩,
    Real.volume_Ioo, sub_zero]

theorem bridgeTest_measurable (s : ℝ) : Measurable (fun p => bridgeTest p s) :=
  (measurable_const.sub (measurable_const.indicator measurableSet_Iio)).div_const _

theorem bridgeTest_memLp {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    MemLp (fun p => bridgeTest p s) 2 unitMeasure := by
  refine MemLp.of_bound (bridgeTest_measurable s).aestronglyMeasurable (bridgeWeight s)⁻¹ ?_
  refine Filter.Eventually.of_forall (fun p => ?_)
  unfold bridgeTest
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (bridgeWeight_pos hs), ← one_div]
  apply div_le_div_of_nonneg_right _ (bridgeWeight_pos hs).le
  unfold Set.indicator
  split <;> exact abs_le.2 (by constructor <;> linarith [hs.1, hs.2])

private theorem bridgeNumerator_product (p s t : ℝ) :
    (s - (Iio s).indicator (fun _ => (1 : ℝ)) p) *
      (t - (Iio t).indicator (fun _ => (1 : ℝ)) p) =
    s*t - s*(Iio t).indicator (fun _ => (1 : ℝ)) p -
      t*(Iio s).indicator (fun _ => (1 : ℝ)) p +
      (Iio (min s t)).indicator (fun _ => (1 : ℝ)) p := by
  by_cases hs : p < s <;> by_cases ht : p < t <;>
    simp [hs, ht, lt_min_iff] <;> ring

/-- The normalized Dirichlet kernel is the Gram kernel of the tests used in
the energy functional. -/
theorem bridgeKernel_eq_integral {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ p, bridgeTest p s * bridgeTest p t ∂unitMeasure) = bridgeKernel s t := by
  have hI (x : ℝ) : Integrable ((Iio x).indicator (fun _ => (1 : ℝ))) unitMeasure :=
    (integrable_const _).indicator measurableSet_Iio
  have hval (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (∫ p, (Iio x).indicator (fun _ => (1 : ℝ)) p ∂unitMeasure) = x := by
    change (∫ p, (Iio x).indicator (1 : ℝ → ℝ) p ∂unitMeasure) = x
    rw [integral_indicator_one measurableSet_Iio, measureReal_def, unitMeasure_Iio hx,
      ENNReal.toReal_ofReal hx.1.le]
  have hm : min s t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hs.1 ht.1, (min_le_left _ _).trans_lt hs.2⟩
  simp only [bridgeTest, bridgeKernel, div_mul_div_comm, bridgeNumerator_product, integral_div]
  have h₁ : Integrable (fun p => s*(Iio t).indicator (fun _ => (1 : ℝ)) p) unitMeasure :=
    (hI t).const_mul s
  have h₂ : Integrable (fun p => t*(Iio s).indicator (fun _ => (1 : ℝ)) p) unitMeasure :=
    (hI s).const_mul t
  have h₃ : Integrable (fun p => s*t - s*(Iio t).indicator (fun _ => (1 : ℝ)) p) unitMeasure :=
    (integrable_const (s*t)).sub h₁
  have h₄ : Integrable (fun p => s*t - s*(Iio t).indicator (fun _ => (1 : ℝ)) p -
      t*(Iio s).indicator (fun _ => (1 : ℝ)) p) unitMeasure := h₃.sub h₂
  rw [integral_add h₄ (hI (min s t)), integral_sub h₃ h₂,
    integral_sub (integrable_const (s*t)) h₁]
  simp only [integral_const_mul, integral_const, hval s hs, hval t ht, hval _ hm,
    probReal_univ, one_smul]
  congr 1
  ring

/-- The feature representing evaluation in the Dirichlet space. -/
def bridgeFeature (s : Ioo (0 : ℝ) 1) : Lp ℝ 2 unitMeasure :=
  (bridgeTest_memLp s.property).toLp (fun p => bridgeTest p s)

theorem bridgeFeature_inner (s t : Ioo (0 : ℝ) 1) :
    ⟪bridgeFeature s, bridgeFeature t⟫_ℝ = bridgeKernel s t := by
  rw [L2.inner_def, ← bridgeKernel_eq_integral s.property t.property]
  apply integral_congr_ae
  filter_upwards [(bridgeTest_memLp s.property).coeFn_toLp, (bridgeTest_memLp t.property).coeFn_toLp]
    with p hs ht
  simp [bridgeFeature, hs, ht, RCLike.inner_apply, mul_comm]

theorem bridgeKernel_diagonal {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : bridgeKernel s s = 1 := by
  rw [bridgeKernel, min_self, show bridgeWeight s * bridgeWeight s = s*(1-s) by
    rw [← pow_two, bridgeWeight, sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.2 hs.2.le))],
    show s-s*s = s*(1-s) by ring, div_self (mul_pos hs.1 (sub_pos.2 hs.2)).ne']

theorem bridgeFeature_norm (s : Ioo (0 : ℝ) 1) : ‖bridgeFeature s‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (bridgeFeature s)
  rw [bridgeFeature_inner, bridgeKernel_diagonal s.property] at h
  nlinarith [norm_nonneg (bridgeFeature s)]


/-- The formula for the unnormalized Dirichlet Green kernel. -/
def unitDirichletGreen (p t : ℝ) : ℝ := min p t - p*t

theorem unitDirichletGreen_normalization {p t : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    bridgeWeight p * bridgeWeight t * bridgeKernel p t = unitDirichletGreen p t := by
  unfold bridgeKernel unitDirichletGreen
  field_simp [(bridgeWeight_pos hp).ne', (bridgeWeight_pos ht).ne']

theorem unitDirichletGreen_certificate {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Continuous (fun p => unitDirichletGreen p t) ∧
    unitDirichletGreen 0 t = 0 ∧ unitDirichletGreen 1 t = 0 ∧
    (∀ p ≤ t, HasDerivWithinAt (fun q => unitDirichletGreen q t) (1-t) (Iic t) p) ∧
    (∀ p ≥ t, HasDerivWithinAt (fun q => unitDirichletGreen q t) (-t) (Ici t) p) := by
  refine ⟨by unfold unitDirichletGreen; fun_prop, ?_, ?_, ?_, ?_⟩
  · simp [unitDirichletGreen, min_eq_left ht.1.le]
  · simp [unitDirichletGreen, min_eq_right ht.2.le]
  · intro p hp
    have he : EqOn (fun q => unitDirichletGreen q t) (fun q => q*(1-t)) (Iic t) := by
      intro q hq
      change min q t - q*t = q*(1-t)
      rw [min_eq_left (show q ≤ t from hq)]
      ring
    simpa only [one_mul] using (((hasDerivAt_id p).mul_const (1-t)).hasDerivWithinAt.congr
      he (he hp))
  · intro p hp
    have he : EqOn (fun q => unitDirichletGreen q t) (fun q => t-q*t) (Ici t) := by
      intro q hq
      change min q t - q*t = t-q*t
      rw [min_eq_right (show t ≤ q from hq)]
    have hd : HasDerivAt (fun q => t-q*t) (-t) p := by
      have h := (hasDerivAt_const p t).sub ((hasDerivAt_id p).mul_const t)
      change HasDerivAt (fun q : ℝ => t-q*t) (0-1*t) p at h
      simpa only [one_mul, zero_sub] using h
    exact hd.hasDerivWithinAt.congr he (he hp)

end
end PersymmetricExtremals.Chains.StringMeasure
