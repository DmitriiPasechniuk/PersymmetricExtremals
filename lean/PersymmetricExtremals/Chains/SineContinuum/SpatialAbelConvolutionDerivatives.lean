import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelProfileDerivativeBounds
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDensityContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

private abbrev abelMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

private def abelEnvelope (t : ℝ) : ℝ := t^(-(2/3:ℝ))/sqrt (1-t)

private def abelConvolutionExponent (k : ℕ) : ℝ := -(k:ℝ)-2/3

private def abelConvolutionKernel (k : ℕ) (v t : ℝ) : ℝ :=
  t^k * iteratedDeriv (k+1) profileAbelPhi (v*t) / sqrt (1-t)

private theorem abelEnvelope_integrable : Integrable abelEnvelope abelMeasure := by
  have h := Complex.betaIntegral_convergent
    (u := (1:ℂ)/3) (v := (1:ℂ)/2) (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  change IntegrableOn abelEnvelope (Ioo (0:ℝ) 1) volume
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply h.norm.congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro t ht
  change ‖(t:ℂ)^((1:ℂ)/3-1)*(1-(t:ℂ))^((1:ℂ)/2-1)‖= _
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht.1,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
  unfold abelEnvelope
  norm_num [Complex.sub_re,Complex.div_re]
  simp only [rpow_neg (sub_nonneg.mpr ht.2.le),sqrt_eq_rpow,div_eq_mul_inv]

def spatialAbelConvolutionMoment (k : ℕ) (v : ℝ) : ℝ :=
  ∫ t, abelConvolutionKernel k v t ∂abelMeasure

private theorem abel_scale_mem {v t : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    v*t ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos hv.1 ht.1,(mul_lt_of_lt_one_right hv.1 ht.2).trans hv.2⟩

private theorem abelConvolutionKernel_measurable (k : ℕ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    AEStronglyMeasurable (abelConvolutionKernel k v) abelMeasure := by
  have hD : ContinuousOn (iteratedDeriv (k+1) profileAbelPhi) (Ioo (0:ℝ) 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rw [iteratedDeriv_eq_iterate]
    exact ((spatialAbelPhi_analyticAt hx).iterated_deriv _).continuousAt
  have hX : ContinuousOn (fun t : ℝ => v*t) (Ioo (0:ℝ) 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have hW := hD.comp hX (fun t ht => abel_scale_mem hv ht)
  have hSq : ContinuousOn (fun t : ℝ => sqrt (1-t)) (Ioo (0:ℝ) 1) :=
    (continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn
  exact ((continuousOn_id.pow k |>.mul hW).div hSq
    (fun t ht => (sqrt_pos_of_pos (sub_pos.mpr ht.2)).ne')).aestronglyMeasurable measurableSet_Ioo

private theorem abelConvolutionKernel_bound (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v∈Ioo (0:ℝ) 1, ∀ t∈Ioo (0:ℝ) 1,
      ‖abelConvolutionKernel k v t‖ ≤ (C*v^(abelConvolutionExponent k))*abelEnvelope t := by
  obtain ⟨C,hC,h⟩ := spatialAbelPhi_iteratedDeriv_power_bound (k+1)
  refine ⟨C,hC,?_⟩
  intro v hv t ht
  have hD := h (v*t) (abel_scale_mem hv ht)
  rw [show (1/3:ℝ)-((k+1:ℕ):ℝ)=abelConvolutionExponent k by
    unfold abelConvolutionExponent; push_cast; ring] at hD
  have htP : 0 ≤ t^k := pow_nonneg ht.1.le _
  rw [abelConvolutionKernel,norm_div,norm_mul,Real.norm_of_nonneg htP,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ t^k*(C*(v*t)^(abelConvolutionExponent k))/sqrt (1-t) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD htP) (sqrt_nonneg _)
    _ = _ := by
      rw [mul_rpow hv.1.le ht.1.le,abelEnvelope,← rpow_natCast]
      have hPow : t^((k:ℕ):ℝ)*t^(abelConvolutionExponent k)=t^(-(2/3:ℝ)) := by
        rw [← rpow_add ht.1,abelConvolutionExponent]
        congr 1
        ring
      rw [← hPow]
      ring

private theorem abelConvolutionKernel_integrable (k : ℕ) {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    Integrable (abelConvolutionKernel k v) abelMeasure := by
  obtain ⟨C,_,h⟩ := abelConvolutionKernel_bound k
  exact (abelEnvelope_integrable.const_mul (C*v^(abelConvolutionExponent k))).mono'
    (abelConvolutionKernel_measurable k hv)
    ((ae_restrict_mem measurableSet_Ioo).mono (fun t ht => h v hv t ht))

private theorem abelConvolutionKernel_hasDerivAt (k : ℕ) {v t : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => abelConvolutionKernel k x t) (abelConvolutionKernel (k+1) v t) v := by
  have h : DifferentiableAt ℝ (iteratedDeriv (k+1) profileAbelPhi) (v*t) := by
    rw [iteratedDeriv_eq_iterate]
    exact ((spatialAbelPhi_analyticAt (abel_scale_mem hv ht)).iterated_deriv _).differentiableAt
  have hD := h.hasDerivAt
  rw [← iteratedDeriv_succ] at hD
  have hC := ((hD.comp v ((hasDerivAt_id v).mul_const t)).const_mul (t^k)).div_const (sqrt (1-t))
  apply hC.congr_deriv
  unfold abelConvolutionKernel
  rw [pow_succ]
  ring

theorem spatialAbelConvolutionMoment_hasDerivAt (k : ℕ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (spatialAbelConvolutionMoment k) (spatialAbelConvolutionMoment (k+1) v) v := by
  obtain ⟨C,hC,hB⟩ := abelConvolutionKernel_bound (k+1)
  let a := v/2
  have ha : 0 < a := div_pos hv.1 (by norm_num)
  have hSym : a < v := by dsimp [a]; linarith [hv.1]
  let B (t : ℝ) := (C*a^(abelConvolutionExponent (k+1)))*abelEnvelope t
  have hS : Ioo a 1 ∈ 𝓝 v := Ioo_mem_nhds hSym hv.2
  have hVB : ∀ᵐ t ∂abelMeasure, ∀ x∈Ioo a 1, ‖abelConvolutionKernel (k+1) x t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro x hx
    have hx' : x∈Ioo (0:ℝ) 1 := ⟨ha.trans hx.1,hx.2⟩
    have hP : abelConvolutionExponent (k+1) ≤ 0 := by
      unfold abelConvolutionExponent
      linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]
    have hT : 0 ≤ abelEnvelope t := div_nonneg (rpow_nonneg ht.1.le _) (sqrt_nonneg _)
    exact (hB x hx' t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha hx.1.le hP) hC) hT)
  have hDiff : ∀ᵐ t ∂abelMeasure, ∀ x∈Ioo a 1,
      HasDerivAt (fun y => abelConvolutionKernel k y t) (abelConvolutionKernel (k+1) x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact fun x hx => abelConvolutionKernel_hasDerivAt k ⟨ha.trans hx.1,hx.2⟩ ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    ((isOpen_Ioo.eventually_mem hv).mono fun x hx => abelConvolutionKernel_measurable k hx)
    (abelConvolutionKernel_integrable k hv) (abelConvolutionKernel_measurable (k+1) hv)
    hVB (abelEnvelope_integrable.const_mul _) hDiff).2

theorem spatialAbelConvolutionMoment_bound (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v∈Ioo (0:ℝ) 1,
      ‖spatialAbelConvolutionMoment k v‖ ≤ C*v^(-(k:ℝ)-2/3) := by
  obtain ⟨B,hB,hbd⟩ := abelConvolutionKernel_bound k
  have hE : Integrable abelEnvelope abelMeasure := abelEnvelope_integrable
  have hE0 : 0 ≤ ∫ t, abelEnvelope t ∂abelMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg (rpow_nonneg ht.1.le _) (sqrt_nonneg _)
  refine ⟨B*(∫ t, abelEnvelope t ∂abelMeasure),mul_nonneg hB hE0,?_⟩
  intro v hv
  unfold spatialAbelConvolutionMoment
  calc
    _ ≤ ∫ t, ‖abelConvolutionKernel k v t‖ ∂abelMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, (B*v^(abelConvolutionExponent k))*abelEnvelope t ∂abelMeasure :=
      integral_mono_ae (abelConvolutionKernel_integrable k hv).norm
        (hE.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono (fun t ht => hbd v hv t ht))
    _ = _ := by rw [integral_const_mul]; unfold abelConvolutionExponent; ring

theorem spatialAbelDensity_eq_convolutionMoment {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    profileAbelDensity v = v * spatialAbelConvolutionMoment 0 v := by
  rw [spatialAbelDensity_rescale (Ioo_subset_Ioc_self hv)]
  have hE : spatialAbelRescaledConvolution v = spatialAbelConvolutionMoment 0 v := by
    unfold spatialAbelRescaledConvolution spatialAbelConvolutionMoment
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change spatialAbelContinuousSlope (v*t)/sqrt (1-t) = _
    unfold abelConvolutionKernel
    rw [iteratedDeriv_succ,iteratedDeriv_zero,spatialAbelContinuousSlope_eq_deriv (abel_scale_mem hv ht)]
    simp
  rw [hE]

end
end PersymmetricExtremals.Chains.SineContinuum
