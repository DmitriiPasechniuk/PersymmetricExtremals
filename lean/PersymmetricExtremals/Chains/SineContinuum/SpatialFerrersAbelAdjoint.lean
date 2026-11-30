import PersymmetricExtremals.Chains.SineContinuum.SpatialFerrersAbelKernel
import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelInversion

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- The Lebesgue adjoint of the article’s normalized Abel transform. -/
def profileAbelAdjoint (K : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1/π)*∫ v in Ioo s 1, K v/sqrt (s*(v-s))

private abbrev μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

private def abelTriangle (s v : ℝ) : ℝ :=
  if s<v then (sqrt (s*(v-s)))⁻¹ else 0

private theorem abelTriangle_measurable :
    Measurable (fun p : ℝ × ℝ => abelTriangle p.2 p.1) := by
  unfold abelTriangle
  exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => (sqrt (p.2*(p.1-p.2)))⁻¹))).ite
    (measurableSet_lt measurable_snd measurable_fst) measurable_const

private theorem abelTriangle_nonneg (s v : ℝ) : 0≤abelTriangle s v := by
  unfold abelTriangle
  split <;> positivity

private theorem abelTriangle_lower_eq {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) (g : ℝ → ℝ) :
    (∫ s, g s*abelTriangle s v ∂μ) = ∫ s in Ioo 0 v, g s/sqrt (s*(v-s)) := by
  have he (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
      g s*abelTriangle s v = (Ioo 0 v).indicator (fun t => g t/sqrt (t*(v-t))) s := by
    by_cases h : s<v
    · rw [abelTriangle,ite_eq_left h,indicator_of_mem (show s∈Ioo 0 v from ⟨hs.1,h⟩),div_eq_mul_inv]
    · rw [abelTriangle,ite_eq_right h,indicator_of_notMem (fun hx => h hx.2),mul_zero]
  change (∫ s in Ioo (0:ℝ) 1, g s*abelTriangle s v) = _
  rw [setIntegral_congr_fun measurableSet_Ioo he,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hv.2.le)]

private theorem abelTriangle_upper_eq {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) (K : ℝ → ℝ) :
    (∫ v, K v*abelTriangle s v ∂μ) = ∫ v in Ioo s 1, K v/sqrt (s*(v-s)) := by
  have he (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
      K v*abelTriangle s v = (Ioo s 1).indicator (fun w => K w/sqrt (s*(w-s))) v := by
    by_cases h : s<v
    · rw [abelTriangle,ite_eq_left h,indicator_of_mem (show v∈Ioo s 1 from ⟨h,hv.2⟩),div_eq_mul_inv]
    · rw [abelTriangle,ite_eq_right h,indicator_of_notMem (fun hx => h hx.1),mul_zero]
  change (∫ v in Ioo (0:ℝ) 1, K v*abelTriangle s v) = _
  rw [setIntegral_congr_fun measurableSet_Ioo he,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]

private theorem abelTriangle_lower_slice {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    Integrable (fun s => abelTriangle s v) μ ∧ (∫ s, abelTriangle s v ∂μ)=π := by
  obtain ⟨hI,hπ⟩ := profileAbel_arcsine_normalization ⟨hv.1,hv.2.le⟩
  refine ⟨?_,?_⟩
  · have he (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
        abelTriangle s v = (Ioo 0 v).indicator (fun t => (sqrt (t*(v-t)))⁻¹) s := by
      by_cases h : s<v
      · rw [abelTriangle,ite_eq_left h,indicator_of_mem (show s∈Ioo 0 v from ⟨hs.1,h⟩)]
      · rw [abelTriangle,ite_eq_right h,indicator_of_notMem (fun hx => h hx.2)]
    change IntegrableOn (fun s => abelTriangle s v) (Ioo (0:ℝ) 1)
    rw [integrableOn_congr_fun he measurableSet_Ioo,IntegrableOn,
      integrable_indicator_iff measurableSet_Ioo,IntegrableOn,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hv.2.le)]
    exact hI
  · have he := abelTriangle_lower_eq hv (fun _ => 1)
    simp only [one_mul,one_div] at he
    exact he.trans hπ

private theorem abelTriangle_product_integrable {K g : ℝ → ℝ}
    (hK : Measurable K) (hKI : Integrable K μ) (hg : Measurable g)
    {B : ℝ} (hB : ∀ s∈Ioo (0:ℝ) 1, ‖g s‖≤B) :
    Integrable (fun p : ℝ × ℝ => K p.1*(g p.2*abelTriangle p.2 p.1)) (μ.prod μ) := by
  have hM := (hK.comp measurable_fst).mul ((hg.comp measurable_snd).mul abelTriangle_measurable)
  have hE : Integrable (fun p : ℝ × ℝ => (B*‖K p.1‖)*abelTriangle p.2 p.1) (μ.prod μ) := by
    refine (integrable_prod_iff (((hK.comp measurable_fst).norm.const_mul B).mul
      abelTriangle_measurable).aestronglyMeasurable).2 ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      change Integrable (fun s => (B*‖K v‖)*abelTriangle s v) μ
      exact (abelTriangle_lower_slice hv).1.const_mul _
    · apply (hKI.norm.const_mul B |>.norm |>.mul_const π).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      change ‖B*‖K v‖‖*π = ∫ s, ‖(B*‖K v‖)*abelTriangle s v‖ ∂μ
      simp_rw [norm_mul (B*‖K v‖), Real.norm_of_nonneg (abelTriangle_nonneg _ _)]
      rw [integral_const_mul,(abelTriangle_lower_slice hv).2]
  apply hE.mono' hM.aestronglyMeasurable
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hM.norm
    (((hK.comp measurable_fst).norm.const_mul B).mul abelTriangle_measurable))).2 ?_
  filter_upwards with v
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  change ‖K v*(g s*abelTriangle s v)‖ ≤ (B*‖K v‖)*abelTriangle s v
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (abelTriangle_nonneg _ _),← mul_assoc,mul_comm B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB s hs) (norm_nonneg _))
    (abelTriangle_nonneg _ _)

theorem profileAbelAdjoint_integrable {K : ℝ → ℝ} (hK : Measurable K)
    (hKI : IntegrableOn K (Ioo (0:ℝ) 1)) :
    IntegrableOn (profileAbelAdjoint K) (Ioo (0:ℝ) 1) := by
  have h := (abelTriangle_product_integrable hK hKI
    (measurable_const (a:=(1:ℝ))) (B:=1) (by simp)).integral_prod_right.const_mul (1/π)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simp only [one_mul,profileAbelAdjoint]
  rw [abelTriangle_upper_eq hs K]

theorem profileAbelAdjoint_pairing {K g : ℝ → ℝ} (hK : Measurable K)
    (hKI : IntegrableOn K (Ioo (0:ℝ) 1)) (hg : Measurable g)
    {B : ℝ} (hB : ∀ s∈Ioo (0:ℝ) 1, ‖g s‖≤B) :
    (∫ s in (0:ℝ)..1, g s*profileAbelAdjoint K s) =
      ∫ v in (0:ℝ)..1, profileAbelTransform g v*K v := by
  have hSwap := integral_integral_swap (f:=fun v s => K v*(g s*abelTriangle s v))
    (abelTriangle_product_integrable hK hKI hg hB)
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  change (∫ s, g s*profileAbelAdjoint K s ∂μ) = ∫ v, profileAbelTransform g v*K v ∂μ
  calc
    _ = (1/π)*∫ s, ∫ v, K v*(g s*abelTriangle s v) ∂μ ∂μ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      simp_rw [mul_left_comm (K _) (g s),integral_const_mul,
        abelTriangle_upper_eq hs K,profileAbelAdjoint]
      ring
    _ = (1/π)*∫ v, ∫ s, K v*(g s*abelTriangle s v) ∂μ ∂μ := by rw [hSwap]
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      change (1/π)*(∫ s, K v*(g s*abelTriangle s v) ∂μ) = profileAbelTransform g v*K v
      rw [integral_const_mul,abelTriangle_lower_eq hv g,profileAbelTransform]
      ring

theorem spatialFerrers_abel_kernel_measurable (n : ℕ) : Measurable (spatialFerrersAbelKernel n) := by
  have hD : Measurable (spatialFerrersPairDerivative n) := measurable_deriv _
  unfold spatialFerrersAbelKernel
  exact (hD.comp (by fun_prop)).div (by fun_prop)

end
end PersymmetricExtremals.Chains.SineContinuum
