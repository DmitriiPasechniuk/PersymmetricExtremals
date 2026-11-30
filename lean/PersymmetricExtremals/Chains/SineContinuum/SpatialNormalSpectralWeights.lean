import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeCovarianceBasis
import PersymmetricExtremals.Chains.SineContinuum.NormalProfileWeights
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalAbsoluteTails

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter StringMeasure
open scoped Topology

noncomputable section

theorem spatialNormal_profileOmega_tendsto (hXi : Tendsto profileXi atTop (𝓝 0)) :
    Tendsto profileOmega atTop (𝓝 0) := by
  have hBound (j : ℕ) : ‖profileOmega j‖≤(3*π/64)*‖profileXi j‖ := by
    have hν : (1/2:ℝ)≤profileFrequency j := by unfold profileFrequency; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd : (1:ℝ)≤4*(profileFrequency j)^2 := by
      have hp : (1/4:ℝ)≤(profileFrequency j)^2 := by
        simpa only [show (1/2:ℝ)^2=1/4 by norm_num] using pow_le_pow_left₀ (by norm_num) hν 2
      linarith
    have hl : 0≤1/(4*(profileFrequency j)^2) := by positivity
    have hu : 1/(4*(profileFrequency j)^2)≤1 := (div_le_one₀ (zero_lt_one.trans_le hd)).2 hd
    have hκ : profileKappa j≤1 := pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hl)
    rw [profileOmega,norm_mul,norm_mul,norm_neg,
      Real.norm_of_nonneg (show 0≤3*π/64 by positivity),
      Real.norm_of_nonneg (show 0≤profileKappa j from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hκ) (norm_nonneg _)
  apply squeeze_zero_norm hBound
  have ht : Tendsto (fun _ : ℕ => (3*π/64)) atTop (𝓝 (3*π/64)) := tendsto_const_nhds
  simpa only [norm_zero,mul_zero] using ht.mul hXi.norm

/-- The quadratic mass of a canonical mode with the `κ_j` factor from (5.2). -/
theorem spatialNormal_kappa_mode_mass (n : ℕ) (s : UnitPoint) :
    profileKappa (n+1)*canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2 =
      2*bridgeWeight s^2*(deriv (legendreValue (n+1)) s)^2/(profileFrequency (n+1))^3 := by
  let j := n+1
  let ν := profileFrequency j
  let d := canonicalBridgeDegree j
  have hν : 0<ν := by dsimp only [ν,profileFrequency]; positivity
  have hd : 0<d := canonicalBridgeDegree_pos (Nat.succ_pos n)
  have hD : d=ν^2-1/4 := by
    dsimp only [d,ν,canonicalBridgeDegree,profileFrequency]
    ring
  have hL : HasDerivAt (legendreValue j) ((shifted j).derivative.eval (s:ℝ)) (s:ℝ) :=
    (shifted j).hasDerivAt (s:ℝ)
  have hS : (canonicalBridgeModeScale j)^2=2*ν/d := by
    unfold canonicalBridgeModeScale
    rw [sq_sqrt (show 0≤(2*(j:ℝ)+1)/d by positivity)]
    dsimp only [d,ν,profileFrequency]
    ring
  have hv : (canonicalBridgeModeValue j s)^2=(2*ν/d)*bridgeWeight s^2*(deriv (legendreValue j) s)^2 := by
    unfold canonicalBridgeModeValue
    rw [mul_pow,mul_pow,neg_sq,hS,hL.deriv]
  have hκ : profileKappa j=(d/ν^2)^2 := by
    unfold profileKappa
    change (1-1/(4*ν^2))^2=(d/ν^2)^2
    congr 1
    rw [hD]
    field_simp [hν.ne']
  change profileKappa j*d⁻¹*(canonicalBridgeModeValue j s)^2=
    2*bridgeWeight s^2*(deriv (legendreValue j) s)^2/ν^3
  rw [hκ,hv]
  field_simp [hν.ne',hd.ne']

/-- The normal weights have uniformly small absolute tails against the canonical modes. -/
theorem spatialNormal_spectral_absolute_tails (hXi : Tendsto profileXi atTop (𝓝 0)) :
    (∀ s : UnitPoint, Summable (fun n =>
      |profileOmega (n+1)*canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2|)) ∧
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ s : UnitPoint,
      (∑' k : ℕ, |profileOmega (k+n+1)*canonicalBridgeLevel (k+n)*canonicalBridgeModeValue (k+n+1) s^2|)≤ε := by
  have hω := (spatialNormal_profileOmega_tendsto hXi).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_apply,mul_assoc] using
    spatialNormal_absolute_tails (fun n => profileOmega (n+1))
      (fun n (s : UnitPoint) => canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2) hω
      (fun n s => mul_nonneg (canonicalBridgeLevel_pos n).le (sq_nonneg _)) canonicalBridgeModeValue_hasSum

end
end PersymmetricExtremals.Chains.SineContinuum
