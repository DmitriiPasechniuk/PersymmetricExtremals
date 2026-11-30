import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelNormalTheorems
import PersymmetricExtremals.Chains.SineContinuum.SpatialGapModeData
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open scoped Topology InnerProductSpace
noncomputable section

private def canonicalModeMass (j : ℕ) (s : UnitPoint) : ℝ :=
  canonicalBridgeLevel j*canonicalBridgeModeValue (j+1) s^2

private theorem canonicalModeMass_nonneg (j : ℕ) (s : UnitPoint) :
    0 ≤ canonicalModeMass j s :=
  mul_nonneg (canonicalBridgeLevel_pos j).le (sq_nonneg _)

private theorem canonicalModeMass_continuous (j : ℕ) : Continuous (canonicalModeMass j) := by
  have hwR : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
  have hw : Continuous (fun s : UnitPoint => bridgeWeight s) := hwR.comp continuous_subtype_val
  have hl : Continuous (fun s : UnitPoint => (shifted (j+1)).derivative.eval (s:ℝ)) :=
    (shifted (j+1)).derivative.continuous.comp continuous_subtype_val
  unfold canonicalModeMass canonicalBridgeModeValue
  exact (((hw.const_mul _).mul hl).pow 2).const_mul _

theorem spatialNormal_integral_hasSum (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    HasSum (fun j => profileOmega (j+1) * canonicalBridgeLevel j *
      ∫ s, canonicalBridgeModeValue (j+1) s^2 ∂θ) (∫ s, spatialNormal s ∂θ) := by
  have hω := spatialNormal_profileOmega_tendsto spatialAbel_profileXi_tendsto_zero
  obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    (Metric.isBounded_range_of_tendsto profileOmega hω)
  have hB (j : ℕ) : ‖profileOmega (j+1)‖ ≤ C := by
    have hx : profileOmega (j+1) ∈ Metric.closedBall (0:ℝ) C := hC (mem_range_self (j+1))
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  let F (j : ℕ) (s : UnitPoint) := profileOmega (j+1) * canonicalModeMass j s
  let B (j : ℕ) (s : UnitPoint) := C*canonicalModeMass j s
  have hS (s : UnitPoint) : HasSum (fun j => B j s) C := by
    simpa only [B,canonicalModeMass,mul_one] using (canonicalBridgeModeValue_hasSum s).mul_left C
  have hI : Integrable (fun s => ∑' j, B j s) θ := by
    have he : (fun s => ∑' j, B j s)=(fun _ : UnitPoint => C) :=
      funext fun s => (hS s).tsum_eq
    rw [he]
    exact integrable_const C
  have h := hasSum_integral_of_dominated_convergence (μ:=θ) (F:=F) (f:=spatialNormal) B
    (fun j => ((canonicalModeMass_continuous j).const_mul _).aestronglyMeasurable) ?_ ?_ hI ?_
  · have he (j : ℕ) : (∫ s, F j s ∂θ) = profileOmega (j+1)*canonicalBridgeLevel j*
        ∫ s, canonicalBridgeModeValue (j+1) s^2 ∂θ := by
      unfold F canonicalModeMass
      rw [integral_const_mul,integral_const_mul,mul_assoc]
    simpa only [he] using h
  · intro j
    exact ae_of_all _ fun s => by
      unfold F B
      rw [norm_mul,Real.norm_of_nonneg (canonicalModeMass_nonneg j s)]
      exact mul_le_mul_of_nonneg_right (hB j) (canonicalModeMass_nonneg j s)
  · exact ae_of_all _ fun s => (hS s).summable
  · exact ae_of_all _ fun s => by
      simpa only [F,canonicalModeMass,← mul_assoc] using spatialNormal_actual_spectral_hasSum s

theorem spatialNormal_defect_integral_hasSum (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    HasSum (fun j => profileOmega (j+1)*spatialModeDefect θ (j+1))
      ((∫ s, spatialNormal s ∂canonicalBridgeMeasure) - ∫ s, spatialNormal s ∂θ) := by
  have h := (spatialNormal_integral_hasSum canonicalBridgeMeasure).sub (spatialNormal_integral_hasSum θ)
  set f := fun j : ℕ => profileOmega (j+1)*spatialModeDefect θ (j+1)
  have he : (fun j : ℕ =>
      profileOmega (j+1)*canonicalBridgeLevel j*(∫ s, canonicalBridgeModeValue (j+1) s^2 ∂canonicalBridgeMeasure) -
      profileOmega (j+1)*canonicalBridgeLevel j*(∫ s, canonicalBridgeModeValue (j+1) s^2 ∂θ)) = f := by
    funext j
    rw [canonicalBridgeMode_square_normalization (Nat.succ_pos j)]
    unfold f spatialModeDefect canonicalBridgeLevel
    rw [spatialModeMoment_eq θ (Nat.succ_pos j)]
    ring
  rwa [he] at h

theorem spatialNormal_defect_absolute (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    Summable (fun j => |profileOmega (j+1)*spatialModeDefect θ (j+1)|) := by
  simpa only [Real.norm_eq_abs] using
    (summable_norm_iff.mpr (spatialNormal_defect_integral_hasSum θ).summable)

def spatialModeDefectPartial (θ : Measure UnitPoint) [IsProbabilityMeasure θ] (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, spatialModeDefect θ (j+1)

theorem spatialNormal_modeDefect_prefix_bound (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    (N : ℕ) : |spatialModeDefectPartial θ N| ≤ 1 := by
  let q (j : ℕ) := ⟪canonicalBridgeCovarianceMode (j+1),
    bridgeCovariance θ (canonicalBridgeCovarianceMode (j+1))⟫_ℝ
  have hq : HasSum q 1 := by
    simpa only [q,canonicalBridgeCovarianceBasis_apply] using
      bridgeCovariance_hasSum_trace θ canonicalBridgeCovarianceBasis
  have hq0 (j : ℕ) : 0 ≤ q j := by
    unfold q
    rw [real_inner_comm]
    exact (bridgeCovariance_positive θ).re_inner_nonneg_left _
  have hqL : 0 ≤ ∑ j ∈ Finset.range N, q j :=
    Finset.sum_nonneg fun j _ => hq0 j
  have hqU := hq.summable.sum_le_tsum (Finset.range N) (fun j _ => hq0 j)
  rw [hq.tsum_eq] at hqU
  have hL0 : 0 ≤ ∑ j ∈ Finset.range N, canonicalBridgeLevel j :=
    Finset.sum_nonneg fun j _ => (canonicalBridgeLevel_pos j).le
  have hLU : (∑ j ∈ Finset.range N, canonicalBridgeLevel j) ≤ 1 := by
    rw [canonicalBridgeLevel_partial_sum N]
    exact sub_le_self _ (by positivity)
  unfold spatialModeDefectPartial spatialModeDefect
  change |∑ j ∈ Finset.range N, (canonicalBridgeLevel j-q j)| ≤ 1
  rw [Finset.sum_sub_distrib,abs_le]
  constructor <;> linarith

theorem spatialNormal_defect_abel_partial (θ : Measure UnitPoint) [IsProbabilityMeasure θ] (N : ℕ) :
    (∑ j ∈ Finset.range N, profileDelta (j+1)*spatialModeDefectPartial θ (j+1)) =
      (∑ j ∈ Finset.range N, profileOmega (j+1)*spatialModeDefect θ (j+1))-
        profileOmega (N+1)*spatialModeDefectPartial θ N := by
  induction N with
  | zero => simp [spatialModeDefectPartial]
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have hE : spatialModeDefectPartial θ (N+1) =
        spatialModeDefectPartial θ N+spatialModeDefect θ (N+1) := Finset.sum_range_succ _ N
    rw [hE,profileDelta]
    ring

theorem spatialNormal_defect_abel_tendsto (θ : Measure UnitPoint) [IsProbabilityMeasure θ] :
    Tendsto (fun N => ∑ j ∈ Finset.range N, profileDelta (j+1)*spatialModeDefectPartial θ (j+1))
      atTop (𝓝 ((∫ s, spatialNormal s ∂canonicalBridgeMeasure) - ∫ s, spatialNormal s ∂θ)) := by
  have hω := (spatialNormal_profileOmega_tendsto spatialAbel_profileXi_tendsto_zero).comp
    (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun N => profileOmega (N+1)*spatialModeDefectPartial θ N) atTop (𝓝 0) := by
    apply squeeze_zero_norm ?_ (show Tendsto (fun N : ℕ => ‖profileOmega (N+1)‖) atTop (𝓝 0) from by
      simpa only [Function.comp_apply,norm_zero] using hω.norm)
    intro N
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using spatialNormal_modeDefect_prefix_bound θ N)
  have hS := (spatialNormal_defect_integral_hasSum θ).tendsto_sum_nat.sub hR
  simpa only [sub_zero,← spatialNormal_defect_abel_partial θ] using hS

end
end PersymmetricExtremals.Chains.SineContinuum
