import PersymmetricExtremals.Chains.Continuum.PackingDensity
import PersymmetricExtremals.Chains.Continuum.OrderedSpectrum
import Mathlib.Basic.Real.Pointwise

namespace PersymmetricExtremals.Chains.Continuum

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

namespace PackingDensity

/-- Multiply the packing density by a positive spectral scale. -/
def dilate (m : PackingDensity) (c : ℝ) (hc : 0 < c) : PackingDensity where
  value x := c * m.value x
  measurable := m.measurable.const_mul c
  nonneg x := mul_nonneg hc.le (m.nonneg x)
  integrable := m.integrable.const_mul c
  bounded := by
    obtain ⟨B, hB⟩ := m.bounded
    exact ⟨c * B, fun x => mul_le_mul_of_nonneg_left (hB x) hc.le⟩

theorem dilate_featureGram (m : PackingDensity) {c : ℝ} (hc : 0 < c) :
    (m.dilate c hc).featureGram = c • m.featureGram := by
  simp only [featureGram, densityOperator, dilate, mul_smul, integral_smul]

private theorem spectrumThresholds_dilate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (k : ℕ)
    {c : ℝ} (hc : 0 < c) :
    spectrumThresholds (c • T) k = c • spectrumThresholds T k := by
  ext r
  constructor
  · intro hr
    change r = 0 ∨ _ at hr
    rcases hr with rfl | ⟨hr, v, a, hv, he, ha⟩
    · exact mem_smul_set.mpr ⟨0, Or.inl rfl, smul_zero c⟩
    · refine mem_smul_set.mpr ⟨r / c, Or.inr ⟨div_nonneg hr hc.le, v,
        fun i => a i / c, hv, ?_, fun i => div_le_div_of_nonneg_right (ha i) hc.le⟩, ?_⟩
      · intro i
        calc
          T (v i) = c⁻¹ • ((c • T) (v i)) := by
            rw [smul_apply, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
          _ = (a i / c) • v i := by
            rw [he i, smul_smul, div_eq_mul_inv, mul_comm (c⁻¹) (a i)]
      · change c * (r / c) = r
        exact mul_div_cancel₀ r hc.ne'
  · rintro ⟨r, hr, rfl⟩
    change r = 0 ∨ _ at hr
    rcases hr with rfl | ⟨hr, v, a, hv, he, ha⟩
    · exact Or.inl (smul_zero c)
    · refine Or.inr ⟨mul_nonneg hc.le hr, v, fun i => c * a i, hv, ?_,
        fun i => mul_le_mul_of_nonneg_left (ha i) hc.le⟩
      intro i
      simp only [smul_apply, he i, mul_smul]

theorem dilate_eigenvalue (m : PackingDensity) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (m.dilate c hc).eigenvalue k = c * m.eigenvalue k := by
  have hOld := congrFun (orderedSpectrum_eq_of_data m.featureSpectralData) k
  have hNew := congrFun (orderedSpectrum_eq_of_data (m.dilate c hc).featureSpectralData) k
  change orderedSpectrum m.featureGram k = m.eigenvalue k at hOld
  change orderedSpectrum (m.dilate c hc).featureGram k = (m.dilate c hc).eigenvalue k at hNew
  rw [← hNew, ← hOld, dilate_featureGram m hc, orderedSpectrum,
    spectrumThresholds_dilate _ _ hc, Real.sSup_smul_of_nonneg hc.le]
  rfl

theorem dilate_energy (m : PackingDensity) {c : ℝ} (hc : 0 < c) :
    (m.dilate c hc).energy = ENNReal.ofReal (c ^ (3/2:ℝ)) * m.energy := by
  unfold energy
  have h (x : ℝ) : ENNReal.ofReal ((m.dilate c hc).value x ^ (3/2:ℝ)) =
      ENNReal.ofReal (c ^ (3/2:ℝ)) * ENNReal.ofReal (m.value x ^ (3/2:ℝ)) := by
    change ENNReal.ofReal ((c * m.value x) ^ (3/2:ℝ)) = _
    rw [Real.mul_rpow hc.le (m.nonneg x),
      ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  simp_rw [h]
  have hm : Measurable m.value := m.measurable
  exact lintegral_const_mul _ (by fun_prop)

end PackingDensity

end
end PersymmetricExtremals.Chains.Continuum
