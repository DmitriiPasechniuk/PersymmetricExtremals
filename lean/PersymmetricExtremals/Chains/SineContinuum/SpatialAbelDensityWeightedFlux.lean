import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelConvolutionDerivatives
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelLegendreDecay
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

private def densityFirst (v : ℝ) : ℝ :=
  spatialAbelConvolutionMoment 0 v + v*spatialAbelConvolutionMoment 1 v

private def densitySecond (v : ℝ) : ℝ :=
  2*spatialAbelConvolutionMoment 1 v + v*spatialAbelConvolutionMoment 2 v

def spatialAbelDensityFlux (v : ℝ) : ℝ := v*(1-v)*densityFirst v

def spatialAbelDensityOperator (v : ℝ) : ℝ := (1-2*v)*densityFirst v+v*(1-v)*densitySecond v

theorem spatialAbelDensity_hasDerivAt {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt profileAbelDensity (densityFirst v) v := by
  have h := (hasDerivAt_id v).mul (spatialAbelConvolutionMoment_hasDerivAt 0 hv)
  apply (h.congr_deriv (by simp [densityFirst])).congr_of_eventuallyEq
  exact (isOpen_Ioo.eventually_mem hv).mono fun p hp => spatialAbelDensity_eq_convolutionMoment hp

private theorem densityFirst_hasDerivAt {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    HasDerivAt densityFirst (densitySecond v) v := by
  have h := (spatialAbelConvolutionMoment_hasDerivAt 0 hv).add
    ((hasDerivAt_id v).mul (spatialAbelConvolutionMoment_hasDerivAt 1 hv))
  apply h.congr_deriv
  simp only [densitySecond,id_eq,one_mul]
  ring

theorem spatialAbelDensityFlux_hasDerivAt {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialAbelDensityFlux (spatialAbelDensityOperator v) v := by
  have h := ((hasDerivAt_id v).mul ((hasDerivAt_id v).const_sub (1:ℝ))).mul
    (densityFirst_hasDerivAt hv)
  apply h.congr_deriv
  simp only [spatialAbelDensityOperator,Pi.mul_apply,id_eq]
  ring

private theorem spatialAbelDensityDerivative_bounds :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ v∈Ioo (0:ℝ) 1,
      ‖densityFirst v‖ ≤ A*v^(-(2/3:ℝ)) ∧ ‖densitySecond v‖ ≤ B*v^(-(5/3:ℝ)) := by
  obtain ⟨C₀,h₀,hB₀⟩ := spatialAbelConvolutionMoment_bound 0
  obtain ⟨C₁,h₁,hB₁⟩ := spatialAbelConvolutionMoment_bound 1
  obtain ⟨C₂,h₂,hB₂⟩ := spatialAbelConvolutionMoment_bound 2
  refine ⟨C₀+C₁,2*C₁+C₂,by positivity,by positivity,?_⟩
  intro v hv
  have h0 := hB₀ v hv
  have h1 := hB₁ v hv
  have h2 := hB₂ v hv
  rw [show -((0:ℕ):ℝ)-2/3= -(2/3) by norm_num] at h0
  rw [show -((1:ℕ):ℝ)-2/3= -(5/3) by norm_num] at h1
  rw [show -((2:ℕ):ℝ)-2/3= -(8/3) by norm_num] at h2
  have hP (x : ℝ) : v*v^x = v^(1+x) := by
    rw [rpow_add hv.1,rpow_one]
  constructor
  · unfold densityFirst
    calc
      _ ≤ ‖spatialAbelConvolutionMoment 0 v‖+v*‖spatialAbelConvolutionMoment 1 v‖ := by
        simpa only [norm_mul,Real.norm_of_nonneg hv.1.le] using norm_add_le
          (spatialAbelConvolutionMoment 0 v) (v*spatialAbelConvolutionMoment 1 v)
      _ ≤ C₀*v^(-(2/3:ℝ))+v*(C₁*v^(-(5/3:ℝ))) :=
        add_le_add h0 (mul_le_mul_of_nonneg_left h1 hv.1.le)
      _ = _ := by
        rw [← mul_left_comm C₁ v, hP,show (1:ℝ)+(-(5/3))= -(2/3) by norm_num]
        ring
  · unfold densitySecond
    calc
      _ ≤ 2*‖spatialAbelConvolutionMoment 1 v‖+v*‖spatialAbelConvolutionMoment 2 v‖ := by
        simpa only [norm_mul,Real.norm_of_nonneg hv.1.le,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
          using norm_add_le (2*spatialAbelConvolutionMoment 1 v) (v*spatialAbelConvolutionMoment 2 v)
      _ ≤ 2*(C₁*v^(-(5/3:ℝ)))+v*(C₂*v^(-(8/3:ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 hv.1.le)
      _ = _ := by
        rw [← mul_left_comm C₂ v,hP,show (1:ℝ)+(-(8/3))= -(5/3) by norm_num]
        ring

private theorem spatialAbelDensityFlux_bound :
    ∃ A : ℝ, 0≤A ∧ ∀ v∈Icc (0:ℝ) 1,
      ‖spatialAbelDensityFlux v‖ ≤ A*(1-v)*v^(1/3:ℝ) := by
  obtain ⟨A,B,hA,_,h⟩ := spatialAbelDensityDerivative_bounds
  refine ⟨A,hA,?_⟩
  intro v hv
  rcases hv.1.eq_or_lt with h0 | hp
  · rw [← h0]
    simp [spatialAbelDensityFlux]
  rcases hv.2.eq_or_lt with rfl | h1
  · simp [spatialAbelDensityFlux]
  unfold spatialAbelDensityFlux
  have hpos : 0 ≤ v*(1-v) := mul_nonneg hp.le (sub_nonneg.mpr h1.le)
  rw [norm_mul,Real.norm_of_nonneg hpos]
  calc
    _ ≤ (v*(1-v))*(A*v^(-(2/3:ℝ))) := mul_le_mul_of_nonneg_left (h v ⟨hp,h1⟩).1 hpos
    _ = _ := by
      have he : v*v^(-(2/3:ℝ))=v^(1/3:ℝ) := by
        rw [show (1/3:ℝ)=1+(-(2/3:ℝ)) by norm_num,rpow_add hp,rpow_one]
      rw [← he]
      ring

theorem spatialAbelDensityFlux_continuousOn :
    ContinuousOn spatialAbelDensityFlux (Icc (0:ℝ) 1) := by
  obtain ⟨A,hA,hBound⟩ := spatialAbelDensityFlux_bound
  have hM : Continuous (fun v : ℝ => A*(1-v)*v^(1/3:ℝ)) := by
    refine (continuous_const.mul (continuous_const.sub continuous_id)).mul ?_
    exact Real.continuous_rpow_const (by norm_num)
  have hCont (v : ℝ) (hz : spatialAbelDensityFlux v=0) (hZ : A*(1-v)*v^(1/3:ℝ)=0) :
      ContinuousWithinAt spatialAbelDensityFlux (Icc (0:ℝ) 1) v := by
    unfold ContinuousWithinAt
    rw [hz]
    have hEv : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] v,
        ‖spatialAbelDensityFlux u‖ ≤ A*(1-u)*u^(1/3:ℝ) :=
      (show ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] v, u ∈ Icc (0:ℝ) 1 from self_mem_nhdsWithin).mono hBound
    have hMt : ContinuousWithinAt (fun u : ℝ => A*(1-u)*u^(1/3:ℝ)) (Icc (0:ℝ) 1) v :=
      hM.continuousAt.continuousWithinAt
    change Tendsto (fun u : ℝ => A*(1-u)*u^(1/3:ℝ)) (𝓝[Icc (0:ℝ) 1] v)
      (𝓝 (A*(1-v)*v^(1/3:ℝ))) at hMt
    rw [hZ] at hMt
    exact squeeze_zero_norm' hEv hMt
  intro v hv
  rcases hv.1.eq_or_lt with h0|h0
  · rw [← h0]
    exact hCont 0 (by simp [spatialAbelDensityFlux]) (by simp)
  rcases hv.2.eq_or_lt with rfl|h1
  · exact hCont 1 (by simp [spatialAbelDensityFlux]) (by simp)
  · exact (spatialAbelDensityFlux_hasDerivAt ⟨h0,h1⟩).continuousAt.continuousWithinAt

private theorem spatialAbelDensityOperator_bound :
    ∃ A : ℝ, 0≤A ∧ ∀ v∈Ioo (0:ℝ) 1,
      ‖spatialAbelDensityOperator v‖ ≤ A*v^(-(2/3:ℝ)) := by
  obtain ⟨A,B,hA,hB,h⟩ := spatialAbelDensityDerivative_bounds
  refine ⟨A+B,by positivity,?_⟩
  intro v hv
  have h1 : ‖1-2*v‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    apply abs_le.2
    constructor <;> linarith [hv.1,hv.2]
  have h2 : 0 ≤ v*(1-v) := mul_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)
  have h3 : v*(1-v) ≤ v := mul_le_of_le_one_right hv.1.le (by linarith [hv.1])
  unfold spatialAbelDensityOperator
  calc
    _ ≤ ‖(1-2*v)*densityFirst v‖+‖v*(1-v)*densitySecond v‖ := norm_add_le _ _
    _ ≤ A*v^(-(2/3:ℝ)) + v*(B*v^(-(5/3:ℝ))) := by
      rw [norm_mul,norm_mul,Real.norm_of_nonneg h2]
      apply add_le_add
      · exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (h v hv).1
      · exact mul_le_mul h3 (h v hv).2 (norm_nonneg _) hv.1.le
    _ = _ := by
      have he : v*v^(-(5/3:ℝ))=v^(-(2/3:ℝ)) := by
        rw [show -(2/3:ℝ)=1+(-(5/3:ℝ)) by norm_num,rpow_add hv.1,rpow_one]
      rw [← he]
      ring

theorem spatialAbelDensityOperator_memLp :
    MemLp spatialAbelDensityOperator (ENNReal.ofReal (4/3))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  obtain ⟨A,hA,hB⟩ := spatialAbelDensityOperator_bound
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hK (k : ℕ) : ContinuousOn (spatialAbelConvolutionMoment k) (Ioo (0:ℝ) 1) :=
    fun v hv => (spatialAbelConvolutionMoment_hasDerivAt k hv).continuousAt.continuousWithinAt
  have h1 : ContinuousOn densityFirst (Ioo (0:ℝ) 1) := (hK 0).add (continuousOn_id.mul (hK 1))
  have h2 : ContinuousOn densitySecond (Ioo (0:ℝ) 1) :=
    ((hK 1).const_mul 2).add (continuousOn_id.mul (hK 2))
  have hD : ContinuousOn spatialAbelDensityOperator (Ioo (0:ℝ) 1) := by
    unfold spatialAbelDensityOperator
    exact ((continuousOn_const.sub (continuousOn_id.const_mul 2)).mul h1).add
      ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul h2)
  have hMeas : AEStronglyMeasurable spatialAbelDensityOperator μ :=
    hD.aestronglyMeasurable measurableSet_Ioo
  apply (integrable_norm_rpow_iff hMeas (by norm_num : ENNReal.ofReal (4/3) ≠ 0)
    ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤4/3)]
  have hPow : Integrable (fun v : ℝ => v^(-(8/9:ℝ))) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num))
  refine (hPow.const_mul (A^(4/3:ℝ))).mono' (hMeas.norm.aemeasurable.pow
    aemeasurable_const |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))]
    with v hv
  rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ (A*v^(-(2/3:ℝ)))^(4/3:ℝ) := rpow_le_rpow (norm_nonneg _) (hB v hv) (by norm_num)
    _ = A^(4/3:ℝ)*v^(-(8/9:ℝ)) := by
      rw [mul_rpow hA (rpow_nonneg hv.1.le _),← rpow_mul hv.1.le]
      norm_num

theorem spatialAbel_profileXi_elementary_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ j ≥ 1, |profileXi j| ≤ C*(j:ℝ)^(-(1/4):ℝ) := by
  apply spatialAbelLegendre_weighted_bound
    (fun v hv => (spatialAbelDensity_hasDerivAt hv).differentiableAt)
    spatialAbelDensityFlux_continuousOn
  · simp [spatialAbelDensityFlux]
  · intro v hv
    rw [(spatialAbelDensity_hasDerivAt hv).deriv]
    rfl
  · exact fun v hv => spatialAbelDensityFlux_hasDerivAt hv
  · exact spatialAbelDensityOperator_memLp

end
end PersymmetricExtremals.Chains.SineContinuum
