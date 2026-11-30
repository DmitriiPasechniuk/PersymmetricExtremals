import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelNormalTheorems
import PersymmetricExtremals.Chains.SineContinuum.SpatialLogConvex

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open scoped Topology Interval InnerProductSpace
noncomputable section

theorem spatialNormal_covariance_injective :
    Function.Injective (bridgeCovariance canonicalBridgeMeasure) := by
  intro u v huv
  have hZ : bridgeCovariance canonicalBridgeMeasure (u-v)=0 := by
    rw [map_sub,huv,sub_self]
  have h := congrArg (fun x => ⟪u-v,x⟫_ℝ) hZ
  rw [bridgeCovariance,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq,inner_zero_right] at h
  have hN : bridgeSampling canonicalBridgeMeasure (u-v)=0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  apply sub_eq_zero.mp
  exact canonicalBridgeSampling_injective (by simpa only [map_zero] using hN)

theorem spatialNormal_parameter_absolute (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    Summable (fun j => |spatialNormalProfileSummand j s|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun j => by simpa only [Real.norm_eq_abs] using spatialNormalProfileSummand_bound j hs)
    spatialAbel_profileXi_abs_summable

theorem spatialNormal_parameter_uniform :
    TendstoUniformlyOn
      (fun N s => ∑ j ∈ Finset.range N, spatialNormalProfileSummand j s)
      (fun s => π*spatialWeight s*(spatialNormalProduct s)^2) atTop (Ioo (0:ℝ) 1) :=
  (tendstoUniformlyOn_tsum_nat spatialAbel_profileXi_abs_summable
    (fun j _ hs => spatialNormalProfileSummand_bound j hs)).congr_right
      (fun _ hs => (spatialNormal_actual_parameter_hasSum hs).tsum_eq)

private theorem spatialNormal_midpoint_F_upper : hypergeometricF (1/2) ≤ 3/2 := by
  let f (φ : ℝ) := 1 / sqrt (1-(1/2)*sin φ^2)
  have hPos (φ : ℝ) : 0 < 1-(1/2)*sin φ^2 := by nlinarith [sin_sq_le_one φ]
  have hF : Continuous f := by
    apply continuous_const.div
    · exact continuous_sqrt.comp (continuous_const.sub
        ((continuous_sin.pow 2).const_mul (1/2:ℝ)))
    · exact fun φ => (sqrt_pos_of_pos (hPos φ)).ne'
  have hB (φ : ℝ) : f φ ≤ 3/2 := by
    have h : sqrt ((2/3:ℝ)^2) ≤ sqrt (1-(1/2)*sin φ^2) :=
      sqrt_le_sqrt (by nlinarith [sin_sq_le_one φ])
    rw [sqrt_sq (by norm_num : (0:ℝ) ≤ 2/3)] at h
    exact (div_le_iff₀ (sqrt_pos_of_pos (hPos φ))).2 (by linarith)
  have hm := intervalIntegral.integral_mono_on (show (0:ℝ)≤π/2 by positivity)
    (hF.intervalIntegrable (μ:=volume) 0 (π/2))
    (intervalIntegrable_const (c:=(3/2:ℝ))) (fun φ _ => hB φ)
  rw [intervalIntegral.integral_const] at hm
  have he : (2/π)*((π/2-0) • (3/2:ℝ)) = 3/2 := by
    rw [smul_eq_mul]
    field_simp [pi_ne_zero]
    ring
  rw [spatialHypergeometric_integral (show (1/2:ℝ)∈Ioo 0 1 by norm_num)]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0≤2/π)).trans_eq he

private theorem spatialNormalSummationWeight_upper {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    spatialNormalSummationWeight s ≤ 2 := by
  have hMid : spatialNormalSummationWeight (1/2) ≤ 2 := by
    have hF0 := (spatialNormal_hypergeometric_ge_one (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)).1
    have hF := pow_le_pow_left₀ (show 0≤hypergeometricF (1/2) by linarith)
      spatialNormal_midpoint_F_upper 4
    unfold spatialNormalSummationWeight spatialWeight spatialNormalProduct spatialNormalF₂
    rw [show (1:ℝ)-1/2=1/2 by norm_num,sq_sqrt (by norm_num)]
    nlinarith
  have hHalf (v : ℝ) (hv : v ∈ Icc (0:ℝ) (1/2)) : spatialNormalSummationWeight v ≤ 2 :=
    (spatialNormalSummationWeight_monotone hv (by norm_num : (1/2:ℝ)∈Icc 0 (1/2)) hv.2).trans hMid
  by_cases h : s ≤ 1/2
  · exact hHalf s ⟨hs.1.le,h⟩
  · have hSym : spatialNormalSummationWeight (1-s)=spatialNormalSummationWeight s := by
      rw [spatialNormalSummationWeight_eq_ZOne,spatialZOne_reflect,← spatialNormalSummationWeight_eq_ZOne]
    rw [← hSym]
    exact hHalf (1-s) ⟨sub_nonneg.mpr hs.2.le,by linarith [not_le.mp h]⟩

theorem spatialNormal_weighted_wronskian_summand_bound (j : ℕ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    ‖profileXi j/(profileFrequency j)^3 *
      (spatialWeight s^4*spatialNormalWronskian hypergeometricF j s*
        spatialNormalWronskian spatialNormalF₂ j s)‖ ≤ 2*(|profileXi j|/profileFrequency j) := by
  have hν : 0<profileFrequency j := by unfold profileFrequency; positivity
  have hA := (spatialNormal_mode_uniform_bound j hs).1.trans
    (mul_le_mul_of_nonneg_left (spatialNormalSummationWeight_upper hs) (sq_nonneg _))
  rw [norm_mul,norm_div,norm_pow,Real.norm_of_nonneg hν.le,Real.norm_eq_abs (profileXi j)]
  refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq ?_
  field_simp [hν.ne']

theorem spatialNormal_weighted_tail_bound {f : ℕ → ℝ}
    (h : ∀ j, ‖f j‖ ≤ 2*(|profileXi j|/profileFrequency j)) (k : ℕ) :
    (∑' j : ℕ, |f (j+(k+1))|) ≤
      2*(∑' j : ℕ, |profileXi (j+(k+1))|/profileFrequency (j+(k+1))) := by
  have hA := (summable_nat_add_iff (k+1)).2 spatialAbel_profileXi_abs_summable
  have hB := hA.mul_left 2
  have hf : Summable (fun j : ℕ => |f (j+(k+1))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => by simpa only [Real.norm_eq_abs] using h (n+(k+1))) hB
  rw [← tsum_mul_left]
  exact hf.tsum_le_tsum (fun j => by simpa only [Real.norm_eq_abs] using h (j+(k+1))) hB

theorem spatialNormal_mode_derivative_reduced (s : UnitPoint) :
    let S := (16*π/3)*spatialNormalModeOperator spatialZOne s-
      (π/3)*(spatialNormalProduct s)^2/spatialWeight s
    HasSum (fun j => profileXi (j+1)/(profileFrequency (j+1))^3*
      (deriv (legendreValue (j+1)) s)^2) S ∧
    S = (16/(3*π*spatialWeight s^2))*(spatialQuadraticProfile s-spatialZ s) ∧
    S = -(32/(3*π*spatialWeight s^2))*spatialNormal s := by
  dsimp only
  let S := (16*π/3)*spatialNormalModeOperator spatialZOne s-
    (π/3)*(spatialNormalProduct s)^2/spatialWeight s
  let f (j : ℕ) := profileXi j/(profileFrequency j)^3*(deriv (legendreValue j) s)^2
  have hF : HasSum f S := spatialNormal_mode_derivative_hasSum spatialAbel_profileXi_abs_summable
    (fun _ hp => spatialNormal_actual_parameter_hasSum hp) s.property
  have h0 : f 0=0 := by simp [f]
  refine ⟨?_,?_,?_⟩
  · simpa only [Finset.sum_range_one,h0,sub_zero] using (hasSum_nat_add_iff' 1).2 hF
  · rw [spatialNormal_B_formula,spatialNormal_Z_formula]
    unfold spatialNormalProduct
    field_simp [show spatialWeight s ≠ 0 from (bridgeWeight_pos s.property).ne']
  · rw [spatialNormal,spatialNormal_B_formula,spatialNormal_Z_formula]
    unfold spatialNormalProduct
    field_simp [show spatialWeight s ≠ 0 from (bridgeWeight_pos s.property).ne']
    ring

theorem spatialNormal_unweighted_mode_mass (j : ℕ) (s : UnitPoint) :
    let ν := profileFrequency (j+1)
    canonicalBridgeLevel j * canonicalBridgeModeValue (j+1) s^2 =
      2*ν*spatialWeight s^2*(deriv (legendreValue (j+1)) s)^2/(ν^2-1/4)^2 := by
  dsimp only
  let ν := profileFrequency (j+1)
  let d := canonicalBridgeDegree (j+1)
  have hd : 0<d := canonicalBridgeDegree_pos (Nat.succ_pos j)
  have hD : d=ν^2-1/4 := by
    unfold d ν canonicalBridgeDegree profileFrequency
    ring
  have hL : HasDerivAt (legendreValue (j+1)) ((shifted (j+1)).derivative.eval (s:ℝ)) (s:ℝ) :=
    (shifted (j+1)).hasDerivAt (s:ℝ)
  have hS : (canonicalBridgeModeScale (j+1))^2=2*ν/d := by
    unfold canonicalBridgeModeScale
    rw [sq_sqrt (show 0≤(2*((j+1:ℕ):ℝ)+1)/d by positivity)]
    unfold ν profileFrequency
    ring
  change d⁻¹*(canonicalBridgeModeValue (j+1) s)^2 =
    2*ν*spatialWeight s^2*(deriv (legendreValue (j+1)) s)^2/(ν^2-1/4)^2
  rw [← hD,canonicalBridgeModeValue,mul_pow,mul_pow,neg_sq,hS,hL.deriv]
  change d⁻¹*(2*ν/d*spatialWeight s^2*((shifted (j+1)).derivative.eval (s:ℝ))^2) = _
  field_simp [hd.ne']

end
end PersymmetricExtremals.Chains.SineContinuum
