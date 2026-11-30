import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelLegendreProjection
import PersymmetricExtremals.Chains.SineContinuum.PeriodAbelInversion
import PersymmetricExtremals.Chains.SineContinuum.SpatialNormalTermwise
import PersymmetricExtremals.Chains.SineContinuum.CanonicalProfile

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set Filter
open PersymmetricExtremals.Chains.Continuum
noncomputable section

theorem spatialAbelTransform_series
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j))
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    HasSum (fun j => spatialAbelLegendreCoefficient j * profileAbelTransform (legendreValue j) v)
      (profileAbelPhi v) := by
  let f (j : ℕ) (s : ℝ) := spatialAbelLegendreCoefficient j * legendreValue j s
  let g (s : ℝ) := (sqrt (s*(v-s)))⁻¹
  have hg : IntegrableOn g (Ioo 0 v) := (profileAbel_arcsine_normalization hv).1
  have hInt := spatialNormal_hasSum_weighted_integral (μ:=volume.restrict (Ioo 0 v)) f g
    (fun j => |spatialAbelLegendreCoefficient j|) hg (spatialAbelLegendreCoefficient_summable hXi)
    (fun j => ((shifted j).continuous.const_mul _).aestronglyMeasurable)
    (fun j => (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => by
      have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,(hs.2.trans_le hv.2).le⟩
      dsimp only [f]
      rw [norm_mul,Real.norm_eq_abs (spatialAbelLegendreCoefficient j)]
      exact mul_le_of_le_one_right (abs_nonneg _) (spatialNormal_legendre_norm_le_one j hs')))
  have hsum :
      (∫ s in Ioo 0 v, (∑' j, f j s)*g s) =
        ∫ s in Ioo 0 v, profileAbelDensity s / sqrt (s*(v-s)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,(hs.2.trans_le hv.2).le⟩
    change (∑' j, spatialAbelLegendreCoefficient j * legendreValue j s) * g s = _
    rw [(spatialAbelLegendre_hasSum hXi hs').tsum_eq]
    rfl
  have hTerm (j : ℕ) : (1/π)*(∫ s in Ioo 0 v, f j s*g s) =
      spatialAbelLegendreCoefficient j * profileAbelTransform (legendreValue j) v := by
    unfold profileAbelTransform
    have hF : (fun s => f j s*g s) = fun s =>
        spatialAbelLegendreCoefficient j * (legendreValue j s / sqrt (s*(v-s))) := by
      funext s
      dsimp only [f,g]
      rw [div_eq_mul_inv,mul_assoc]
    rw [hF,integral_const_mul]
    ring
  have h := hInt.mul_left (1/π)
  simp_rw [hTerm,hsum] at h
  change HasSum _ (profileAbelTransform profileAbelDensity v) at h
  rwa [profileAbelTransform_density ⟨hv.1.le,hv.2⟩] at h

private theorem legendreValue_eq_legendre (j : ℕ) (s : ℝ) :
    legendreValue j s = legendre j (1-2*s) := by
  simp only [legendreValue,legendre,show (1-(1-2*s))/2=s by ring]

theorem spatialAbelProfile_angular_hasSum
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => sin (π*t)*(2*profileXi j/(π*profileFrequency j))*
      legendre j (cos (π*t))^2) ((sineDensity t)^2) := by
  have hθ : π*t ∈ Ioo 0 π := ⟨mul_pos pi_pos ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos⟩
  have hs : 0 < sin (π*t) := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hv : sin (π*t)^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos hs 2,pow_le_one₀ hs.le (sin_le_one _)⟩
  have hTerm (j : ℕ) : profileAbelTransform (legendreValue j) (sin (π*t)^2) =
      legendre j (cos (π*t))^2 := by
    rw [funext (legendreValue_eq_legendre j)]
    exact (profileAbel_legendre hθ).2
  have h := (spatialAbelTransform_series hXi hv).mul_left (sin (π*t))
  simp_rw [hTerm,profileAbelPhi_on_angular ht, ← mul_assoc] at h
  change HasSum _ (sin (π*t)*(sineDensity t^2/sin (π*t))) at h
  rwa [mul_div_cancel₀ _ hs.ne'] at h

private theorem spatialAbelProfile_level_eq (j : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    profileXi j * referenceEigenvalue j * upsilon j t^2 =
      sin (π*t) * spatialAbelLegendreCoefficient j * legendre j (cos (π*t))^2 := by
  have hθ : π*t ∈ Ioo 0 π := ⟨mul_pos pi_pos ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos⟩
  have hν : 0 < (j:ℝ)+1/2 := by positivity
  have h : 0 ≤ π*((j:ℝ)+1/2)*sin (π*t) :=
    (mul_pos (mul_pos pi_pos hν) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).le
  rw [canonical_mode_formula,mul_pow,sq_sqrt h]
  rw [referenceEigenvalue_eq]
  unfold spatialAbelLegendreCoefficient profileFrequency
  field_simp [pi_ne_zero,hν.ne']

theorem spatialAbelProfile_spectral_hasSum
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => profileXi j * referenceEigenvalue j * upsilon j t^2) ((sineDensity t)^2) := by
  simp_rw [spatialAbelProfile_level_eq _ ht]
  exact spatialAbelProfile_angular_hasSum hXi ht

theorem spatialAbelProfile_angular_uniform
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j)) :
    TendstoUniformlyOn
      (fun N t => ∑ j ∈ Finset.range N, sin (π*t)*spatialAbelLegendreCoefficient j*
        legendre j (cos (π*t))^2)
      (fun t => (sineDensity t)^2) atTop (Ioo (0:ℝ) 1) := by
  apply (tendstoUniformlyOn_tsum_nat (spatialAbelLegendreCoefficient_summable hXi) ?_).congr_right
  · exact fun t ht => (spatialAbelProfile_angular_hasSum hXi ht).tsum_eq
  · intro j t _
    let p := (1-cos (π*t))/2
    have hp : p∈Icc (0:ℝ) 1 := by
      dsimp [p]
      constructor <;> linarith [neg_one_le_cos (π*t),cos_le_one (π*t)]
    have hL : ‖legendre j (cos (π*t))‖ ≤ 1 := spatialNormal_legendre_norm_le_one j hp
    have hS : ‖sin (π*t)‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using abs_sin_le_one (π*t)
    rw [norm_mul,norm_mul,Real.norm_eq_abs (spatialAbelLegendreCoefficient j),norm_pow]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (pow_le_one₀ (norm_nonneg _) hL)).trans (mul_le_of_le_one_left (abs_nonneg _) hS)

theorem spatialAbelProfile_spectral_uniform
    (hXi : Summable (fun j => |profileXi j| / profileFrequency j)) :
    TendstoUniformlyOn
      (fun N t => ∑ j ∈ Finset.range N, profileXi j * referenceEigenvalue j * upsilon j t^2)
      (fun t => (sineDensity t)^2) atTop (Ioo (0:ℝ) 1) := by
  apply (spatialAbelProfile_angular_uniform hXi).congr
  refine Eventually.of_forall fun N t ht => ?_
  exact Finset.sum_congr rfl fun j _ => (spatialAbelProfile_level_eq j ht).symm

end
end PersymmetricExtremals.Chains.SineContinuum
