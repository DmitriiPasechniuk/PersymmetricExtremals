import PersymmetricExtremals.Chains.GroundState.StringCoordinate

namespace PersymmetricExtremals.Chains.GroundState

open MeasureTheory Real Set
open scoped ENNReal InnerProductSpace
noncomputable section

variable (m : Continuum.PackingDensity) (hm : 0 < ∫ x, m.value x)
  (hc : HasCompactSupport m.value)

/-- The total mass before normalization. -/
def varpi : ℝ := ∫ x, m.value x * groundProduct m hm x

include hc

private theorem product_bounded :
    ∀ x, ‖groundProduct m hm x‖ ≤
      ‖groundVector m hm‖^2 / (leftCoefficient m hm * rightCoefficient m hm) := by
  obtain ⟨hl, hr⟩ := coefficients_pos m hm hc
  intro x
  have hb : ground m hm x ≤ ‖groundVector m hm‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (Continuum.feature x) (groundVector m hm)
    rw [Sobolev.packing_reproducing, Continuum.feature_norm, one_mul, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hp := ground_positive m hm x
  rw [Real.norm_of_nonneg (groundProduct_pos m hm hc x).le, groundProduct, uMinus, uPlus,
    div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by
    rw [pow_two]
    exact mul_le_mul hb hb hp.le (norm_nonneg _)) (mul_nonneg hl.le hr.le)

theorem varpi_integrable : Integrable (fun x => m.value x * groundProduct m hm x) := by
  have h := m.integrable.bdd_mul (groundProduct_continuous m hm hc).aestronglyMeasurable
    (Filter.Eventually.of_forall (product_bounded m hm hc))
  simpa only [mul_comm] using h

theorem varpi_pos : 0 < varpi m hm := by
  have hn : ∀ᵐ x, 0 ≤ m.value x * groundProduct m hm x :=
    Filter.Eventually.of_forall (fun x => mul_nonneg (m.nonneg x) (groundProduct_pos m hm hc x).le)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro hz
  have h := (integral_eq_zero_iff_of_nonneg_ae hn (varpi_integrable m hm hc)).mp hz.symm
  have hv : m.value =ᵐ[volume] 0 := by
    filter_upwards [h] with x hx
    exact (mul_eq_zero.mp hx).resolve_right (groundProduct_pos m hm hc x).ne'
  have hzero : (∫ x, m.value x) = 0 := by
    simpa using integral_congr_ae hv
  exact hm.ne' hzero

/-- The normalized string density in the `y` coordinate. -/
def stringDensity (y : ℝ) : ℝ :=
  let x := (coordinateIso m hm hc).symm y
  m.value x * groundProduct m hm x^2 / varpi m hm

theorem stringDensity_at_coordinate (x : ℝ) :
    stringDensity m hm hc (coordinate m hm x) = m.value x * groundProduct m hm x^2 / varpi m hm := by
  let e := coordinateIso m hm hc
  change m.value (e.symm (e x)) * groundProduct m hm (e.symm (e x))^2 / varpi m hm = _
  rw [e.symm_apply_apply]

theorem stringDensity_nonneg (y : ℝ) : 0 ≤ stringDensity m hm hc y := by
  unfold stringDensity
  exact div_nonneg (mul_nonneg (m.nonneg _) (sq_nonneg _)) (varpi_pos m hm hc).le

theorem stringDensity_measurable : Measurable (stringDensity m hm hc) := by
  have h := (coordinateIso m hm hc).symm.continuous.measurable
  exact ((m.measurable.comp h).mul
    (((groundProduct_continuous m hm hc).measurable.comp h).pow_const 2)).div_const _

theorem stringDensity_compact : HasCompactSupport (stringDensity m hm hc) := by
  have hK := hc.image (coordinate_continuous m hm hc)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro y hy
  let e := coordinateIso m hm hc
  refine ⟨e.symm y, subset_tsupport _ ?_, e.apply_symm_apply y⟩
  intro hz
  exact hy (by simp [stringDensity, e, hz])

/-- The probability measure of the ground-state string. -/
def stringMeasure : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (stringDensity m hm hc y))

/-- Change of variables from the density weighted by the normalized ground product. -/
theorem stringMeasure_eq_map :
    stringMeasure m hm hc = (volume.withDensity
      (fun x => ENNReal.ofReal (m.value x * groundProduct m hm x / varpi m hm))).map
      (coordinate m hm) := by
  ext s hs
  have hmeas := (coordinate_continuous m hm hc).measurable
  unfold stringMeasure
  rw [withDensity_apply _ hs, Measure.map_apply hmeas hs,
    withDensity_apply _ (hmeas hs)]
  have hi : coordinate m hm '' (coordinate m hm ⁻¹' s) = s :=
    (coordinate_surjective m hm hc).image_preimage s
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := coordinate m hm ⁻¹' s)
    (hmeas hs) (fun x _ => (coordinate_hasDerivAt m hm hc x).hasDerivWithinAt)
    (coordinate_strictMono m hm hc).injective.injOn
    (fun y => ENNReal.ofReal (stringDensity m hm hc y))
  rw [hi] at h
  rw [h]
  apply lintegral_congr
  intro x
  have hp := groundProduct_pos m hm hc x
  rw [stringDensity_at_coordinate, abs_of_pos (inv_pos.mpr hp),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  congr 1
  field_simp [hp.ne']

theorem stringMeasure_probability : IsProbabilityMeasure (stringMeasure m hm hc) := by
  constructor
  rw [stringMeasure_eq_map, Measure.map_apply (coordinate_continuous m hm hc).measurable
    MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfi := (varpi_integrable m hm hc).div_const (varpi m hm)
  have hn : ∀ᵐ x, 0 ≤ m.value x * groundProduct m hm x / varpi m hm :=
    Filter.Eventually.of_forall (fun x => div_nonneg
      (mul_nonneg (m.nonneg x) (groundProduct_pos m hm hc x).le) (varpi_pos m hm hc).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hn, integral_div]
  change ENNReal.ofReal (varpi m hm / varpi m hm) = 1
  rw [div_self (varpi_pos m hm hc).ne', ENNReal.ofReal_one]

/-- Half the mean pairwise distance in the normalized string coordinate. -/
def halfMeanDistance : ℝ :=
  (1/2) * ∫ y, ∫ y', |y-y'| * stringDensity m hm hc y * stringDensity m hm hc y'

def stringShape : ℝ := coupling m * varpi m hm * halfMeanDistance m hm hc

/-- The Lean index `k` denotes (k+1) in the article's spectrum. -/
def normalizedEigenvalue (m : Continuum.PackingDensity) (k : ℕ) : ℝ :=
  m.eigenvalue k / m.eigenvalue 0

/-- The Lean index `k` denotes (k+2) in the article's transformed spectrum. -/
def transformedEigenvalue (m : Continuum.PackingDensity) (k : ℕ) : ℝ :=
  normalizedEigenvalue m (k+1) / (1 - normalizedEigenvalue m (k+1))

end
end PersymmetricExtremals.Chains.GroundState
