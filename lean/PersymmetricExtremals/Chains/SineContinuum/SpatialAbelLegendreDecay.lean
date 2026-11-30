import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelLegendreProjection
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Polynomial Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

private abbrev profileVolume : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

private instance : IsFiniteMeasure profileVolume := by
  constructor
  rw [Measure.restrict_apply_univ,Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem legendre_memLp_four (j : ℕ) :
    MemLp (legendreValue j) 4 profileVolume := by
  apply MemLp.of_bound (f := legendreValue j) (shifted j).continuous.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  exact spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self hp)

private theorem legendre_L4_integral_bound (j : ℕ) :
    (∫ p, ‖legendreValue j p‖ ^ (4:ℝ) ∂profileVolume) ≤ (1:ℝ)/(2*(j:ℝ)+1) := by
  have h4 := (legendre_memLp_four j).integrable_norm_pow (p := 4) (by norm_num)
  have h2 := ((shifted j).continuous.pow 2).integrableOn_Icc (μ:=volume) (a:=0) (b:=1)
  have hm : Integrable (fun p => legendreValue j p^2) profileVolume :=
    h2.mono_set Ioo_subset_Icc_self
  have h4' : Integrable (fun p => ‖legendreValue j p‖ ^ (4:ℝ)) profileVolume := by
    change Integrable (fun p => ‖legendreValue j p‖ ^ ((4:ℕ):ℝ)) profileVolume
    simpa only [rpow_natCast] using h4
  have hSq : (∫ p, legendreValue j p^2 ∂profileVolume) = 1/(2*(j:ℝ)+1) := by
    rw [← legendre_norm]
    unfold legendreNorm polynomialIntegral
    change (∫ p in Ioo (0:ℝ) 1, legendreValue j p^2) =
      ∫ p in (0:ℝ)..1, (shifted j*shifted j).eval p
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    simp only [eval_mul,pow_two,legendreValue]
  rw [← hSq]
  apply integral_mono_ae h4' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hB := spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self hp)
  have hS : ‖legendreValue j p‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hB
  calc
    _ = ‖legendreValue j p‖^2 * ‖legendreValue j p‖^2 := by
      rw [show (4:ℝ)=(4:ℕ) by norm_num,rpow_natCast]
      ring
    _ ≤ ‖legendreValue j p‖^2 := mul_le_of_le_one_right (by positivity) hS
    _ = _ := by rw [Real.norm_eq_abs,sq_abs]

private theorem legendre_holder_integral (G : ℝ → ℝ)
    (hG : MemLp G (ENNReal.ofReal (4/3)) profileVolume) (j : ℕ) :
    ‖∫ p, G p*legendreValue j p ∂profileVolume‖ ≤
      (∫ p, ‖G p‖ ^ (4/3:ℝ) ∂profileVolume) ^ (3/4:ℝ) *
        ((1:ℝ)/(2*(j:ℝ)+1)) ^ (1/4:ℝ) := by
  have hc : (4/3:ℝ).HolderConjugate 4 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have hL : MemLp (legendreValue j) (ENNReal.ofReal 4) profileVolume := by
    convert legendre_memLp_four j using 1
    norm_num
  calc
    _ ≤ ∫ p, ‖G p‖*‖legendreValue j p‖ ∂profileVolume := by
      simpa only [norm_mul] using
        (norm_integral_le_integral_norm (μ := profileVolume) (fun p => G p*legendreValue j p))
    _ ≤ _ := by
      have h := integral_mul_norm_le_Lp_mul_Lq (μ := profileVolume) hc hG hL
      rw [show (1/(4/3):ℝ)=3/4 by norm_num] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (integral_nonneg fun _ => by positivity) _))
      exact rpow_le_rpow (integral_nonneg fun _ => by positivity)
        (legendre_L4_integral_bound j) (by norm_num)

theorem legendre_flux_pairing {f flux G : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hd : ∀ v∈Ioo (0:ℝ) 1, DifferentiableAt ℝ f v)
    (hFlux : ContinuousOn flux (Icc (0:ℝ) 1))
    (hEnds : flux 0 = 0 ∧ flux 1 = 0)
    (hE : ∀ v∈Ioo (0:ℝ) 1, flux v = v*(1-v)*deriv f v)
    (hD : ∀ v∈Ioo (0:ℝ) 1, HasDerivAt flux (G v) v)
    (hInt : Integrable G profileVolume) (j : ℕ) :
    ((j:ℝ)*(j+1)) * (∫ v in (0:ℝ)..1, f v*legendreValue j v) =
      -(∫ v, G v*legendreValue j v ∂profileVolume) := by
  let L := legendreValue j
  let D (v : ℝ) := (shifted j).derivative.eval v
  let M : ℝ := (j:ℝ)*(j+1)
  let Q (v : ℝ) := v*(1-v)*D v
  let J (v : ℝ) := f v*Q v-flux v*L v
  have hL : Continuous L := (shifted j).continuous
  have hQ : Continuous Q :=
    (continuous_id.mul (continuous_const.sub continuous_id)).mul (shifted j).derivative.continuous
  have hJ : ContinuousOn J (Icc (0:ℝ) 1) :=
    (hf.mul hQ.continuousOn).sub (hFlux.mul hL.continuousOn)
  have hQ' (v : ℝ) : HasDerivAt Q (-M*L v) v := by
    have h1 := ((hasDerivAt_id v).mul ((hasDerivAt_id v).const_sub (1:ℝ))).mul
      ((shifted j).derivative.hasDerivAt v)
    apply h1.congr_deriv
    unfold M L legendreValue
    simp only [Pi.mul_apply,id_eq]
    linear_combination shifted_ode j v
  have hJ' (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      HasDerivAt J (-M*(f v*L v)-G v*L v) v := by
    have h := ((hd v hv).hasDerivAt.mul (hQ' v)).sub
      ((hD v hv).mul ((shifted j).hasDerivAt v))
    apply h.congr_deriv
    change deriv f v*Q v+f v*(-M*L v) - (G v*L v+flux v*D v) = _
    rw [hE v hv]
    unfold Q
    ring
  have hB : Integrable (fun v => G v*L v) profileVolume := by
    apply (hInt.norm).mono'
    · exact hInt.aestronglyMeasurable.mul hL.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (spatialNormal_legendre_norm_le_one j (Ioo_subset_Icc_self hv))
  have hBI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hB
  have hAI : IntervalIntegrable (fun v => -M*(f v*L v)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact (hf.mul hL.continuousOn).const_mul _)
  have hEnd0 : J 0 = 0 := by simp [J,Q,hEnds.1]
  have hEnd1 : J 1 = 0 := by simp [J,Q,hEnds.2]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hJ hJ' (hAI.sub hBI)
  rw [hEnd0,hEnd1,sub_self,intervalIntegral.integral_sub hAI hBI,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one
      (f:=fun v => G v*L v),integral_Ioc_eq_integral_Ioo] at h
  change M*(∫ v in (0:ℝ)..1, f v*L v) = _
  linarith only [h]

theorem spatialAbelLegendre_weighted_bound {flux G : ℝ → ℝ}
    (hd : ∀ v∈Ioo (0:ℝ) 1, DifferentiableAt ℝ profileAbelDensity v)
    (hFlux : ContinuousOn flux (Icc (0:ℝ) 1))
    (hEnds : flux 0 = 0 ∧ flux 1 = 0)
    (hE : ∀ v∈Ioo (0:ℝ) 1, flux v = v*(1-v)*deriv profileAbelDensity v)
    (hD : ∀ v∈Ioo (0:ℝ) 1, HasDerivAt flux (G v) v)
    (hG : MemLp G (ENNReal.ofReal (4/3)) profileVolume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ 1, |profileXi j| ≤ C * (j:ℝ)^(-(1/4):ℝ) := by
  let E := (∫ p, ‖G p‖ ^ (4/3:ℝ) ∂profileVolume) ^ (3/4:ℝ)
  have hE0 : 0 ≤ E := rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hI : Integrable G profileVolume := hG.integrable (by norm_num)
  refine ⟨2*π*E, by positivity,?_⟩
  intro j hj
  have hj₀ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  let M := (j:ℝ)*(j+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hR : profileFrequency j^2/M ≤ 2 := by
    have he : profileFrequency j^2 = M+1/4 := by unfold profileFrequency M; ring
    rw [he,div_le_iff₀ hM]
    have hL : 1 ≤ M := by dsimp [M]; nlinarith
    linarith
  have hp := legendre_flux_pairing spatialAbelDensity_continuousOn hd hFlux hEnds hE hD hI j
  have hs : (∫ v in (0:ℝ)..1, profileAbelDensity v*legendreValue j v) =
      -(∫ v, G v*legendreValue j v ∂profileVolume)/M := by
    apply (eq_div_iff hM.ne').2
    rw [mul_comm]
    exact hp
  have hx : profileXi j = π*profileFrequency j^2*
      (∫ v in (0:ℝ)..1, profileAbelDensity v*legendreValue j v) := by
    unfold profileXi
    congr 1
    apply intervalIntegral.integral_congr
    intro p _
    have he : legendre j (1-2*p)=legendreValue j p := by
      unfold legendre legendreValue
      rw [show (1-(1-2*p))/2=p by ring]
    exact congrArg (fun x => profileAbelDensity p*x) he
  have hJ : (1/(2*(j:ℝ)+1):ℝ)^(1/4:ℝ) ≤ (j:ℝ)^(-(1/4):ℝ) := by
    calc
      _ ≤ (1/(j:ℝ))^(1/4:ℝ) := rpow_le_rpow (by positivity)
        (one_div_le_one_div_of_le (by positivity) (by linarith)) (by norm_num)
      _ = _ := by rw [div_rpow zero_le_one (by positivity : 0 ≤ (j:ℝ)),
        one_rpow,one_div,rpow_neg (by positivity)]
  rw [hx,hs,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_nonneg (sq_nonneg _),
    abs_div,abs_neg,abs_of_pos hM,← Real.norm_eq_abs]
  calc
    _ = (π*(profileFrequency j^2/M))*‖∫ v, G v*legendreValue j v ∂profileVolume‖ := by ring
    _ ≤ 2*π*(E*((1:ℝ)/(2*(j:ℝ)+1))^(1/4:ℝ)) := by
      apply mul_le_mul
      · linarith [mul_le_mul_of_nonneg_left hR pi_pos.le]
      · exact legendre_holder_integral G hG j
      · positivity
      · positivity
    _ ≤ _ := by
      rw [show 2*π*E*(j:ℝ)^(-(1/4):ℝ) = 2*π*(E*(j:ℝ)^(-(1/4):ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hE0) (show 0≤2*π by positivity)

end
end PersymmetricExtremals.Chains.SineContinuum
