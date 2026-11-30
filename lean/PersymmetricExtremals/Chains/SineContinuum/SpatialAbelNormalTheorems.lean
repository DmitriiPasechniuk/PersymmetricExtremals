import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelDensityWeightedFlux
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelProfileExpansion
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open PersymmetricExtremals.Chains.Continuum
open scoped Topology

noncomputable section

theorem spatialAbel_profileXi_tendsto_zero : Tendsto profileXi atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := spatialAbel_profileXi_elementary_bound
  have h := (tendsto_rpow_neg_atTop (show 0<(1/4:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hLim : Tendsto (fun j : ℕ => C*(j:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using h.const_mul C
  refine squeeze_zero_norm' ?_ hLim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  rw [Real.norm_eq_abs]
  exact hB j hj

theorem spatialAbel_profileXi_abs_summable :
    Summable (fun j => |profileXi j|/profileFrequency j) := by
  obtain ⟨C,hC,hB⟩ := spatialAbel_profileXi_elementary_bound
  have hS : Summable (fun j : ℕ => C*(j:ℝ)^(-(5/4):ℝ)) :=
    (summable_nat_rpow.2 (by norm_num)).mul_left C
  apply (summable_nat_add_iff 1).1
  apply Summable.of_nonneg_of_le _ _ ((summable_nat_add_iff 1).2 hS)
  · intro j
    have hν : 0 < profileFrequency (j+1) := by unfold profileFrequency; positivity
    exact div_nonneg (abs_nonneg _) hν.le
  · intro j
    let m := j+1
    have hm : m ≥ 1 := by omega
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hν : (m:ℝ) ≤ profileFrequency m := by unfold profileFrequency; linarith
    change |profileXi m|/profileFrequency m ≤ C*(m:ℝ)^(-(5/4):ℝ)
    calc
      _ ≤ |profileXi m|/(m:ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) hm0 hν
      _ ≤ (C*(m:ℝ)^(-(1/4):ℝ))/(m:ℝ) := div_le_div_of_nonneg_right (hB m hm) hm0.le
      _ = _ := by
        rw [mul_div_assoc]
        have he : (m:ℝ)^(-(1/4):ℝ)/(m:ℝ)=(m:ℝ)^(-(5/4):ℝ) := by
          calc
            _ = (m:ℝ)^(-(1/4):ℝ)/(m:ℝ)^(1:ℝ) := by rw [rpow_one]
            _ = _ := by rw [← rpow_sub hm0,show -(1/4:ℝ)-1= -(5/4:ℝ) by norm_num]
        rw [he]

theorem spatialAbelProfile_actual_angular_hasSum {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => sin (π*t)*(2*profileXi j/(π*profileFrequency j))*
      legendre j (cos (π*t))^2) ((sineDensity t)^2) :=
  spatialAbelProfile_angular_hasSum spatialAbel_profileXi_abs_summable ht

theorem spatialAbelProfile_actual_spectral_hasSum {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => profileXi j*referenceEigenvalue j*upsilon j t^2) ((sineDensity t)^2) :=
  spatialAbelProfile_spectral_hasSum spatialAbel_profileXi_abs_summable ht

theorem spatialNormal_actual_parameter_hasSum {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => spatialNormalProfileSummand j p) (π*spatialWeight p*(spatialNormalProduct p)^2) :=
  spatialNormal_profile_parameter_hasSum (fun _ ht => spatialAbelProfile_actual_angular_hasSum ht) hp

theorem spatialNormal_actual_spectral_hasSum (s : UnitPoint) :
    HasSum (fun n => profileOmega (n+1)*canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2)
      (spatialNormal s) :=
  spatialNormal_spectral_hasSum spatialAbel_profileXi_abs_summable
    (fun _ hp => spatialNormal_actual_parameter_hasSum hp) s

theorem spatialNormal_actual_uniform :
    TendstoUniformly
      (fun N (s : UnitPoint) => ∑ n ∈ Finset.range N,
        profileOmega (n+1)*canonicalBridgeLevel n*canonicalBridgeModeValue (n+1) s^2)
      spatialNormal atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := (spatialNormal_spectral_absolute_tails spatialAbel_profileXi_tendsto_zero).2
    (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn s
  let f (k : ℕ) := profileOmega (k+1)*canonicalBridgeLevel k*canonicalBridgeModeValue (k+1) s^2
  have hMain : HasSum f (spatialNormal s) := spatialNormal_actual_spectral_hasSum s
  have hDiff := hMain.summable.sum_add_tsum_nat_add n
  rw [hMain.tsum_eq] at hDiff
  have hA : Summable (fun k : ℕ => |f (k+n)|) := (summable_nat_add_iff n).2
    ((spatialNormal_spectral_absolute_tails spatialAbel_profileXi_tendsto_zero).1 s)
  have hAbs : |∑' k : ℕ, f (k+n)| ≤ ∑' k : ℕ, |f (k+n)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f:=fun k : ℕ => f (k+n)) (by simpa only [Real.norm_eq_abs] using hA)
  rw [Real.dist_eq,abs_sub_comm]
  change |(∑ k ∈ Finset.range n,f k)-spatialNormal s| < ε
  rw [← hDiff,sub_add_cancel_left,abs_neg]
  exact (hAbs.trans (hN n hn s)).trans_lt (by linarith)

end
end PersymmetricExtremals.Chains.SineContinuum
