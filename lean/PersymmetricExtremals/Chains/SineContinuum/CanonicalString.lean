import PersymmetricExtremals.Chains.SineContinuum.CanonicalGround
import PersymmetricExtremals.Chains.SineContinuum.CanonicalProfile

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory Filter
open scoped Topology ENNReal Interval
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The product of the two identical normalized full-line ground states. -/
def canonicalProduct (x : ℝ) : ℝ := canonicalGround x * canonicalGround x

theorem canonicalProduct_X {t : ℝ} (ht : t ∈ Ioo 0 1) :
    canonicalProduct (X t) = sin (π*t) / sineDensity t := by
  unfold canonicalProduct
  rw [canonicalGround_X ht, ← pow_two,
    sq_sqrt (div_nonneg (sin_interior_pos ht).le
      ((sineDensity_eq_phi ht).symm ▸ (SineJacobi.phi_pos ht).le))]

/-- The quantile of the normalized canonical string in the (y) coordinate. -/
def canonicalQuantile (p : ℝ) : ℝ := log (p / (1-p)) / (2*π)

theorem canonicalQuantile_measurable : Measurable canonicalQuantile :=
  (measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))).div_const _

theorem canonicalQuantile_derivative {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt canonicalQuantile (1 / (2*π*p*(1-p))) p := by
  have h₁ : 0 < 1-p := sub_pos.mpr hp.2
  have hd := ((hasDerivAt_id p).div
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)) h₁.ne').log (div_pos hp.1 h₁).ne'
  convert hd.div_const (2*π) using 1
  · funext q
    simp only [canonicalQuantile, Pi.div_apply, Pi.sub_apply, id_eq, div_eq_mul_inv]
  · simp only [Pi.div_apply, Pi.sub_apply, id_eq]
    field_simp [pi_ne_zero, hp.1.ne', h₁.ne']
    ring

theorem canonicalQuantile_strictMono : StrictMonoOn canonicalQuantile (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1)
    (fun _ hp => (canonicalQuantile_derivative hp).continuousAt.continuousWithinAt)
  intro p hp
  have hp' := interior_subset hp
  rw [(canonicalQuantile_derivative hp').deriv]
  exact one_div_pos.mpr (mul_pos (mul_pos (by positivity) hp'.1) (sub_pos.mpr hp'.2))

/-- Choose (y=0) when (p=1/2), and use the inverse (T) of the full-line coordinate. -/
def canonicalStringY (x : ℝ) : ℝ := canonicalQuantile (sineParameter (T x))

private theorem canonicalStringY_measurable : Measurable canonicalStringY :=
  canonicalQuantile_measurable.comp
    ((by unfold sineParameter; fun_prop : Continuous sineParameter).measurable.comp T_continuous.measurable)

theorem canonicalStringY_X {t : ℝ} (ht : t ∈ Ioo 0 1) :
    canonicalStringY (X t) = log (tan (π*t/2)) / π := by
  have h₀ : 0 < π*t/2 := by have := ht.1; positivity
  have h₁ : π*t/2 < π/2 := by nlinarith [mul_lt_mul_of_pos_left ht.2 pi_pos]
  have hc : 0 < cos (π*t/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩
  have hRatio : tan (π*t/2)^2 = sineParameter t/(1-sineParameter t) := by
    unfold sineParameter
    rw [show 1 - sin (π*t/2)^2 = cos (π*t/2)^2 by
      linarith [sin_sq_add_cos_sq (π*t/2)], tan_eq_sin_div_cos, div_pow]
  rw [canonicalStringY, T_X ht, canonicalQuantile, ← hRatio, log_pow]
  push_cast
  ring

theorem canonicalStringY_derivative (x : ℝ) :
    HasDerivAt canonicalStringY (canonicalProduct x)⁻¹ x := by
  let t := T x
  have ht := T_mem x
  have hx := X_derivative ht
  have hT : HasDerivAt T (sineDensity t) x := by
    have hd := hx.of_local_left_inverse (g := T) (a := x) T_continuous.continuousAt
      (inv_ne_zero (SineJacobi.phi_pos ht).ne') (Eventually.of_forall X_T)
    change HasDerivAt T (sineDensity (T x)) x
    rw [sineDensity_eq_phi ht]
    simpa only [inv_inv] using hd
  have hp := sineParameter_mem ht
  have h := (canonicalQuantile_derivative hp).comp x ((sineParameter_hasDerivAt t).comp x hT)
  have hy := canonicalProduct_X ht
  rw [X_T] at hy
  have hSin : sin (π*t)^2 = 4*sineParameter t*(1-sineParameter t) := by
    calc
      sin (π*t)^2 = (2*sqrt (sineParameter t*(1-sineParameter t)))^2 := by rw [sin_eq_two_weight ht]
      _ = _ := by rw [mul_pow, sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]; ring
  change HasDerivAt canonicalStringY
    ((1 / (2*π*sineParameter t*(1-sineParameter t))) * (π/2 * sin (π*t) * sineDensity t)) x at h
  have hs := (sin_interior_pos ht).ne'
  have he : (1 / (2*π*sineParameter t*(1-sineParameter t))) *
      (π/2 * sin (π*t)) = (sin (π*t))⁻¹ := by
    dsimp [t] at *
    field_simp [pi_ne_zero, hs, hp.1.ne', (sub_pos.mpr hp.2).ne']
    nlinarith [hSin]
  rw [← mul_assoc, he] at h
  have hu : (canonicalProduct x)⁻¹ = (sin (π*t))⁻¹ * sineDensity t := by
    rw [hy, inv_div, div_eq_mul_inv, mul_comm]
  rwa [hu]

theorem canonicalStringY_chain {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun s => canonicalStringY (X s)) (1/sin (π*t)) t := by
  have h := (canonicalStringY_derivative (X t)).comp t (X_derivative ht)
  rw [canonicalProduct_X ht, sineDensity_eq_phi ht] at h
  have he : (sin (π*t) / SineJacobi.phi t)⁻¹ * (SineJacobi.phi t)⁻¹ = 1/sin (π*t) := by
    field_simp [(sin_interior_pos ht).ne', (SineJacobi.phi_pos ht).ne']
  simpa only [he, Function.comp_def] using h

/-- The (m_*U) mass from Lemma 3.5. -/
def canonicalVarpi : ℝ :=
  ∫ x, canonicalProduct x ∂canonicalDensity.measure

theorem canonicalVarpi_integral :
    canonicalVarpi = ∫ x, canonicalDensity.value x * canonicalProduct x := by
  unfold canonicalVarpi
  rw [Continuum.PackingDensity.measure, integral_withDensity_eq_integral_toReal_smul
    canonicalDensity.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (canonicalDensity.nonneg _), smul_eq_mul]

theorem canonicalVarpi_eq : canonicalVarpi = 2/π := by
  unfold canonicalVarpi
  rw [canonicalDensity_measure_eq]
  have h : (∫ t in Ioo (0 : ℝ) 1, canonicalProduct (X t) * sineDensity t) =
      ∫ t in Ioo (0 : ℝ) 1, sin (π*t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change canonicalProduct (X t)*sineDensity t = sin (π*t)
    rw [canonicalProduct_X ht, div_mul_cancel₀ _ ((sineDensity_eq_phi ht).symm ▸ (SineJacobi.phi_pos ht).ne')]
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => sin t) pi_ne_zero]
  norm_num [integral_sin, div_eq_mul_inv, mul_comm]

private theorem canonicalParam_image : sineParameter '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro p ⟨t, ht, rfl⟩
    exact sineParameter_mem ht
  · intro p hp
    obtain ⟨t, ht, htp⟩ := sineCoordinate_surjective (Ioo_subset_Icc_self hp)
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | hi
      · rw [sineCoordinate_zero] at htp
        have := hp.1
        linarith
      · rw [sineCoordinate_one] at htp
        have := hp.2
        linarith
      · exact hi
    exact ⟨t, ht', (sineParameter_eq_coordinate t).trans htp⟩

/-- The canonical string probability: the pushforward under `canonicalStringY` of the density
`m_* U / ϖ` in `x`. -/
def canonicalStringMeasure : Measure ℝ :=
  (volume.withDensity (fun x => ENNReal.ofReal
    (canonicalDensity.value x * canonicalProduct x / canonicalVarpi))).map canonicalStringY

theorem canonicalStringMeasure_eq :
    canonicalStringMeasure = (volume.restrict (Ioo (0 : ℝ) 1)).map canonicalQuantile := by
  ext s hs
  rw [canonicalStringMeasure, Measure.map_apply canonicalStringY_measurable hs,
    Measure.map_apply canonicalQuantile_measurable hs,
    withDensity_apply _ (canonicalStringY_measurable hs)]
  let g : ℝ → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hn (x : ℝ) : g (canonicalStringY x) *
      ENNReal.ofReal (canonicalDensity.value x * canonicalProduct x / canonicalVarpi) =
      (canonicalStringY ⁻¹' s).indicator (fun x => ENNReal.ofReal
        (canonicalDensity.value x * canonicalProduct x / canonicalVarpi)) x := by
    by_cases h : canonicalStringY x ∈ s <;> simp [g, h, Set.mem_preimage]
  have hp : (fun p => g (canonicalQuantile p)) =
      (canonicalQuantile ⁻¹' s).indicator (fun _ => 1) := by
    funext p
    by_cases h : canonicalQuantile p ∈ s <;> simp [g,h,Set.mem_preimage]
  have hR : (∫⁻ p in Ioo (0 : ℝ) 1, g (canonicalQuantile p)) =
      (volume.restrict (Ioo (0 : ℝ) 1)) (canonicalQuantile ⁻¹' s) := by
    rw [hp, lintegral_indicator (canonicalQuantile_measurable hs), lintegral_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [← hR, ← lintegral_indicator (canonicalStringY_measurable hs)]
  simp_rw [← hn]
  have hx := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (fun t ht => (X_derivative ht).hasDerivWithinAt) X_strictMono.monotoneOn
    (fun x => g (canonicalStringY x) *
      ENNReal.ofReal (canonicalDensity.value x * canonicalProduct x / canonicalVarpi))
  rw [X_image_univ, Measure.restrict_univ] at hx
  rw [hx]
  have ht := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (fun t _ => (sineParameter_hasDerivAt t).hasDerivWithinAt)
    (fun a ha b hb hab => by simp only [sineParameter_eq_coordinate]; exact
      sineCoordinate_strictMono.monotoneOn (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab)
    (fun p => g (canonicalQuantile p))
  rw [canonicalParam_image] at ht
  rw [ht]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hφ := SineJacobi.phi_pos ht
  have hsin := sin_interior_pos ht
  change ENNReal.ofReal (SineJacobi.phi t)⁻¹ *
    (g (canonicalStringY (X t)) * ENNReal.ofReal (m (X t) * canonicalProduct (X t) / canonicalVarpi)) =
      ENNReal.ofReal ((π/2)*sin (π*t)) * g (canonicalQuantile (sineParameter t))
  rw [canonicalStringY, T_X ht, canonicalVarpi_eq, m_X ht, canonicalProduct_X ht,
    sineDensity_eq_phi ht]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hφ.le), mul_comm (g _)]
  congr 2
  field_simp [pi_ne_zero, hφ.ne']

instance canonicalMeasure_probability : IsProbabilityMeasure canonicalStringMeasure := by
  constructor
  rw [canonicalStringMeasure_eq, Measure.map_apply canonicalQuantile_measurable MeasurableSet.univ]
  simp [Real.volume_Ioo]

end
end PersymmetricExtremals.Chains.SineContinuum
