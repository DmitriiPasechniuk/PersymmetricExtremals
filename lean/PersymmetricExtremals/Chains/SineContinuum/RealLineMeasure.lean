import PersymmetricExtremals.Chains.SineContinuum.SineCoordinate
import PersymmetricExtremals.Chains.SineContinuum.KernelIdentity

/-! The full real-line change of variables is an equality of measures.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real Filter MeasureTheory
open scoped ENNReal
attribute [local instance] Measure.Subtype.measureSpace
set_option backward.isDefEq.respectTransparency false

/-- The open interval `(0, 1)` inside `[0, 1]`. -/
def interiorInterval : Set LegendreInterval := {t | (t:ℝ) ∈ Ioo (0:ℝ) 1}

/-- Measurability: `Measurable (fun t : LegendreInterval => X t)`. -/
theorem X_interval_measurable : Measurable (fun t : LegendreInterval => X t) := by
  have hc : ContinuousOn (fun t : LegendreInterval => X t) interiorInterval :=
    X_continuousOn.comp continuous_subtype_val.continuousOn (fun _ ht => ht)
  apply hc.measurable_of_countable_compl
  apply (show ({(0:LegendreInterval),(1:LegendreInterval)} : Set LegendreInterval).Countable from
    ((finite_singleton _).insert _).countable).mono
  intro t ht
  have hh : ¬ (t:ℝ) ∈ Ioo (0:ℝ) 1 := ht
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.property with h | h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h
  · exact (hh h).elim

/-- The bound `0 ≤ SineJacobi.phi t`. -/
theorem phi_interval_nonnegative (t : LegendreInterval) : 0 ≤ SineJacobi.phi t := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.property with h | h | h
  · rw [h,phi_product,l_zero]; simp
  · rw [h,phi_product,l_one]; simp
  · exact (SineJacobi.phi_pos h).le

/-- The weight `1/√φ` on `[0, 1]`, used to transport `L²(0, 1)` to the real line.
-/
def realLineWeight : Continuum.L2Weight (volume : Measure LegendreInterval) where
  w t := (√(SineJacobi.phi t))⁻¹
  measurable := by
    have hc : Continuous (fun t : LegendreInterval => SineJacobi.phi t) :=
      phi_continuousOn.comp_continuous continuous_subtype_val (fun t => t.property)
    exact hc.measurable.sqrt.inv
  nonzero := by
    filter_upwards [interval_interior_ae] with t ht
    exact inv_ne_zero (sqrt_pos.mpr (SineJacobi.phi_pos ht)).ne'

/-- The identity `realLineWeight.density t=ENNReal.ofReal ((SineJacobi.phi t)⁻¹)`. -/
theorem realLineWeight_density (t : LegendreInterval) :
    realLineWeight.density t=ENNReal.ofReal ((SineJacobi.phi t)⁻¹) := by
  dsimp [Continuum.L2Weight.density,realLineWeight]
  rw [inv_pow,sq_sqrt (phi_interval_nonnegative t)]

/-- The identity `(∫⁻ x, g x)=∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal ((SineJacobi.phi t)⁻¹)*g (X
t)`.
-/
theorem coordinate_lintegral (g : ℝ → ℝ≥0∞) :
    (∫⁻ x, g x)=∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal ((SineJacobi.phi t)⁻¹)*g (X t) := by
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (fun _ ht => (X_derivative ht).hasDerivWithinAt) X_strictMono.monotoneOn g
  rw [X_image_univ,Measure.restrict_univ] at h
  exact h

/-- The full real-line change of variables is an equality of measures.

The bound `MeasurePreserving (fun t : LegendreInterval => X t)
realLineWeight.measure volume`.
-/
theorem X_interval_measurePreserving :
    MeasurePreserving (fun t : LegendreInterval => X t) realLineWeight.measure volume := by
  constructor
  · exact X_interval_measurable
  · apply Measure.ext
    intro s hs
    rw [Measure.map_apply X_interval_measurable hs,Continuum.L2Weight.measure,
      withDensity_apply _ (X_interval_measurable hs)]
    have he : (∫⁻ t in (fun t : LegendreInterval => X t) ⁻¹' s, realLineWeight.density t)=
        ∫⁻ t : LegendreInterval, ENNReal.ofReal ((SineJacobi.phi t)⁻¹)*s.indicator (fun _ => 1) (X t) := by
      rw [← lintegral_indicator (X_interval_measurable hs)]
      apply lintegral_congr
      intro t
      by_cases ht : X (t:ℝ) ∈ s <;> simp [ht,realLineWeight_density]
    rw [he]
    change (∫⁻ t : LegendreInterval, ENNReal.ofReal ((SineJacobi.phi t)⁻¹)*s.indicator (fun _ => 1) (X t)
      ∂volume.comap ((↑) : LegendreInterval → ℝ))=_
    rw [lintegral_subtype_comap (s := Icc (0:ℝ) 1) measurableSet_Icc
      (fun t : ℝ => ENNReal.ofReal ((SineJacobi.phi t)⁻¹)*s.indicator (fun _ => 1) (X t))]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,← coordinate_lintegral]
    simp [hs]

/-- The inverse sine coordinate as a map into `[0, 1]`. -/
def T_interval (x : ℝ) : LegendreInterval := ⟨T x,⟨(T_mem x).1.le,(T_mem x).2.le⟩⟩

/-- Measurability: `Measurable T_interval`. -/
theorem T_interval_measurable : Measurable T_interval :=
  T_continuous.measurable.subtype_mk

/-- The inverse sine coordinate pushes Lebesgue measure on `ℝ` to the weighted measure. -/
theorem T_interval_measurePreserving : MeasurePreserving T_interval volume realLineWeight.measure := by
  constructor
  · exact T_interval_measurable
  · rw [← X_interval_measurePreserving.map_eq,Measure.map_map T_interval_measurable X_interval_measurable]
    have he : (T_interval ∘ (fun t : LegendreInterval => X t))=ᵐ[realLineWeight.measure] id := by
      apply realLineWeight.weight_ac.ae_eq
      filter_upwards [interval_interior_ae] with t ht
      exact Subtype.ext (T_X ht)
    rw [Measure.map_congr he,Measure.map_id]

end
end PersymmetricExtremals.Chains.SineContinuum
