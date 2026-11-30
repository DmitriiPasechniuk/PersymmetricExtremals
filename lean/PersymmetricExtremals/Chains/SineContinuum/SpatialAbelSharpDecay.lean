import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDensityWeightedFlux
import PersymmetricExtremals.Chains.SineContinuum.ShiftedLegendreLogCutoff

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set
open scoped Interval ENNReal
noncomputable section

/-- The first Abel-density integration by parts in the unrestricted interval
  integral used by the second, cutoff-dependent integration by parts. -/
theorem spatialAbelDensity_operator_pairing (j : ℕ) :
    ((j:ℝ)*(j+1))*(∫ v in (0:ℝ)..1, profileAbelDensity v*legendreValue j v) =
      -(∫ v in (0:ℝ)..1, spatialAbelDensityOperator v*legendreValue j v) := by
  have hG : Integrable spatialAbelDensityOperator (volume.restrict (Ioo (0:ℝ) 1)) :=
    spatialAbelDensityOperator_memLp.integrable (by norm_num)
  have hE (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      spatialAbelDensityFlux v=v*(1-v)*deriv profileAbelDensity v := by
    rw [(spatialAbelDensity_hasDerivAt hv).deriv]
    rfl
  have hp := legendre_flux_pairing spatialAbelDensity_continuousOn
    (fun _ hv => (spatialAbelDensity_hasDerivAt hv).differentiableAt)
    spatialAbelDensityFlux_continuousOn (by simp [spatialAbelDensityFlux]) hE
    (fun _ hv => spatialAbelDensityFlux_hasDerivAt hv) hG j
  rw [intervalIntegral.integral_of_le zero_le_one (f := fun v => spatialAbelDensityOperator v*legendreValue j v),
    integral_Ioc_eq_integral_Ioo]
  exact hp

private theorem spatialAbel_profileXi_cutoff_one (j : ℕ) (hj : 1≤j) {C : ℝ} (hC : 0≤C)
    (hI : |∫ v in (0:ℝ)..1, spatialAbelDensityOperator v*legendreValue j v| ≤
      (20*C)*(1+log (profileFrequency j))^2/profileFrequency j) :
    |profileXi j| ≤ (40*π*C)*(1+log (profileFrequency j))^2/profileFrequency j := by
  let ν := profileFrequency j
  let M : ℝ := (j:ℝ)*(j+1)
  let I := ∫ v in (0:ℝ)..1, spatialAbelDensityOperator v*legendreValue j v
  have hjR : (1:ℝ)≤(j:ℝ) := by exact_mod_cast hj
  have hν : 0<ν := by unfold ν profileFrequency; positivity
  have hM : 0<M := by unfold M; positivity
  have hνM : ν^2≤2*M := by
    unfold ν profileFrequency M
    nlinarith only [hjR,sq_nonneg ((j:ℝ)-1)]
  have hx : profileXi j=π*ν^2*(∫ v in (0:ℝ)..1, profileAbelDensity v*legendreValue j v) := by
    unfold profileXi ν
    congr 1
    apply intervalIntegral.integral_congr
    intro p _
    have he : legendre j (1-2*p)=legendreValue j p := by
      unfold legendre legendreValue
      rw [show (1-(1-2*p))/2=p by ring]
    exact congrArg (fun x => profileAbelDensity p*x) he
  have hx' : M*profileXi j= -(π*ν^2*I) := by
    rw [hx]
    calc
      _ = (π*ν^2)*(M*(∫ v in (0:ℝ)..1, profileAbelDensity v*legendreValue j v)) := by ring
      _ = _ := by rw [spatialAbelDensity_operator_pairing]; unfold I; ring
  apply le_of_mul_le_mul_left ?_ hM
  calc
    _ = |M*profileXi j| := by rw [abs_mul,abs_of_pos hM]
    _ = (π*ν^2)*|I| := by rw [hx',abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤π*ν^2)]
    _ ≤ (π*ν^2)*((20*C)*(1+log ν)^2/ν) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ (π*(2*M))*((20*C)*(1+log ν)^2/ν) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hνM pi_pos.le) (by positivity)
    _ = _ := by ring

/-- Upgrade the cutoff estimate to the rate for all profile coefficients,
  absorbing the degree zero in the same constant. -/
theorem spatialAbel_profileXi_logarithmic_bound_of_pairing {C : ℝ} (hC : 0≤C)
    (hPairing : ∀ j≥1, |∫ v in (0:ℝ)..1, spatialAbelDensityOperator v*legendreValue j v| ≤
      (20*C)*(1+log (profileFrequency j))^2/profileFrequency j) :
    ∃ K : ℝ, 0<K ∧ ∀ j : ℕ, |profileXi j| ≤ K*(1+log (profileFrequency j))^2/profileFrequency j := by
  let q₀ := (1+log (profileFrequency 0))^2/profileFrequency 0
  have hq₀ : 0<q₀ := by
    have hν : profileFrequency 0=1/2 := by norm_num [profileFrequency]
    have hl : log (2:ℝ)<1 := by
      have h := log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
      linarith only [h]
    have hp : 0<1+log (1/2:ℝ) := by rw [one_div,log_inv]; linarith only [hl]
    unfold q₀
    rw [hν]
    exact div_pos (sq_pos_of_pos hp) (by norm_num)
  let K := max (1:ℝ) (max (40*π*C) (|profileXi 0|/q₀))
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro j
  by_cases hj : j=0
  · rw [hj]
    have h : |profileXi 0|/q₀≤K := (le_max_right _ _).trans (le_max_right _ _)
    have hq := (div_le_iff₀ hq₀).1 h
    refine hq.trans_eq ?_
    unfold q₀
    ring
  · have hj₁ : 1≤j := by omega
    have h : 40*π*C≤K := (le_max_left _ _).trans (le_max_right _ _)
    exact (spatialAbel_profileXi_cutoff_one j hj₁ hC (hPairing j hj₁)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _))
        (by unfold profileFrequency; positivity))

end
end PersymmetricExtremals.Chains.SineContinuum
