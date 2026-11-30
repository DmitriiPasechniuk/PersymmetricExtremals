import PersymmetricExtremals.Chains.SineContinuum.LegendreHilbertBasis
import PersymmetricExtremals.Chains.SineContinuum.LegendreEigenfunctions
import PersymmetricExtremals.Chains.Continuum.WeightedL2
import PersymmetricExtremals.Chains.Continuum.MeasureUnitary
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The unitary change of variables, initially in shifted Legendre coordinates s=(1-cos(πt))/2.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Measure.Subtype.measureSpace

/-- The sine coordinate `(1 - cos (π t))/2`. -/
def sineCoordinate (t : ℝ) : ℝ := (1-cos (π*t))/2
/-- The Jacobian `(π/2) sin (π t)` of the sine coordinate. -/
def sineJacobian (t : ℝ) : ℝ := (π/2)*sin (π*t)

/-- The derivative `HasDerivAt sineCoordinate (sineJacobian t) t`. -/
theorem sineCoordinate_derivative (t : ℝ) :
    HasDerivAt sineCoordinate (sineJacobian t) t := by
  have h := ((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul π).cos)).div_const 2
  convert h using 1
  · rfl
  · dsimp [sineJacobian]; ring

/-- The identity `sineCoordinate 0=0`. -/
theorem sineCoordinate_zero : sineCoordinate 0=0 := by simp [sineCoordinate]
/-- The identity `sineCoordinate 1=1`. -/
theorem sineCoordinate_one : sineCoordinate 1=1 := by simp [sineCoordinate]
/-- Continuity: `Continuous sineCoordinate`. -/
theorem sineCoordinate_continuous : Continuous sineCoordinate := by unfold sineCoordinate; fun_prop

/-- The bound `0 ≤ sineJacobian t`. -/
theorem sineJacobian_nonnegative {t : ℝ} (ht : t ∈ LegendreInterval) : 0 ≤ sineJacobian t :=
  mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos,ht.1],by nlinarith [pi_pos,ht.2]⟩)

/-- The bound `0 < sineJacobian t`. -/
theorem sineJacobian_positive {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < sineJacobian t :=
  mul_pos (by positivity) (sin_pos_of_mem_Ioo ⟨by nlinarith [pi_pos,ht.1],by nlinarith [pi_pos,ht.2]⟩)

/-- Membership: `sineCoordinate t ∈ LegendreInterval`. -/
theorem sineCoordinate_mem (t : LegendreInterval) : sineCoordinate t ∈ LegendreInterval := by constructor <;> dsimp [sineCoordinate] <;> nlinarith [cos_le_one (π*t),neg_one_le_cos (π*t)]

/-- The sine coordinate is strictly increasing on `[0, 1]`. -/
theorem sineCoordinate_strictMono : StrictMonoOn sineCoordinate LegendreInterval := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1) sineCoordinate_continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(sineCoordinate_derivative t).deriv]
  exact sineJacobian_positive ht

/-- The sine coordinate maps `[0, 1]` onto itself. -/
theorem sineCoordinate_surjective : SurjOn sineCoordinate LegendreInterval LegendreInterval := by
  have h := sineCoordinate_continuous.continuousOn.surjOn_Icc
    (s := LegendreInterval) (a := 0) (b := 1) (by norm_num) (by norm_num)
  simpa only [sineCoordinate_zero,sineCoordinate_one] using h

/-- The sine coordinate as an order isomorphism of `[0, 1]`.
-/
def sineCoordinateIso : LegendreInterval ≃o LegendreInterval :=
  StrictMono.orderIsoOfSurjective (fun t => ⟨sineCoordinate t,sineCoordinate_mem t⟩)
    (fun a b hab => sineCoordinate_strictMono a.property b.property hab)
    (fun y => by
      obtain ⟨x,hx,he⟩ := sineCoordinate_surjective y.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩)

/-- The identity `(sineCoordinateIso t:ℝ)=sineCoordinate t`. -/
theorem sineCoordinateIso_apply (t : LegendreInterval) :
    (sineCoordinateIso t:ℝ)=sineCoordinate t :=
  congrArg Subtype.val (congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) t)

/-- The sine coordinate as a measurable equivalence of `[0, 1]`.
-/
def sineCoordinateEquiv : LegendreInterval ≃ᵐ LegendreInterval :=
  sineCoordinateIso.toHomeomorph.toMeasurableEquiv

/-- The eventual or almost-everywhere property `∀ᵐ t : LegendreInterval
∂volume, (t:ℝ) ∈ Ioo (0:ℝ) 1`.
-/
theorem interval_interior_ae : ∀ᵐ t : LegendreInterval ∂volume, (t:ℝ) ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [volume.ae_ne (0:LegendreInterval),volume.ae_ne (1:LegendreInterval)] with t h0 h1
  constructor
  · exact lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm))
  · exact lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))

/-- The weight `√(sineJacobian)` on `[0, 1]`.
-/
def sineWeight : Continuum.L2Weight (volume : Measure LegendreInterval) where
  w t := √(sineJacobian t)
  measurable := by dsimp [sineJacobian]; fun_prop
  nonzero := by
    filter_upwards [interval_interior_ae] with t ht
    exact (sqrt_pos.mpr (sineJacobian_positive ht)).ne'

/-- The identity `sineWeight.density t=ENNReal.ofReal (sineJacobian t)`. -/
theorem sineWeight_density (t : LegendreInterval) :
    sineWeight.density t=ENNReal.ofReal (sineJacobian t) :=
  congrArg ENNReal.ofReal (sq_sqrt (sineJacobian_nonnegative t.property))

/-- The identity `sineWeight.measure (Iic t)=ENNReal.ofReal (sineCoordinate t)`. -/
theorem sineWeight_Iic (t : LegendreInterval) :
    sineWeight.measure (Iic t)=ENNReal.ofReal (sineCoordinate t) := by
  rw [Continuum.L2Weight.measure,withDensity_apply _ measurableSet_Iic]
  simp only [sineWeight_density]
  change (∫⁻ a in Iic t, ENNReal.ofReal (sineJacobian (a:ℝ)) ∂volume.comap ((↑) : LegendreInterval → ℝ))=_
  rw [setLIntegral_subtype measurableSet_Icc (Iic t) (fun x : ℝ => ENNReal.ofReal (sineJacobian x)),image_subtype_val_Icc_Iic]
  have hd : IntervalIntegrable sineJacobian volume 0 t := by
    exact (by unfold sineJacobian; fun_prop : Continuous sineJacobian).intervalIntegrable 0 t
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Icc_of_le t.property.1).mp hd)]
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le t.property.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => sineCoordinate_derivative x)
      hd,sineCoordinate_zero,sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sineJacobian_nonnegative ⟨hx.1,hx.2.trans t.property.2⟩

/-- The instance `IsFiniteMeasure sineWeight.measure`.
-/
instance sineWeight_finiteMeasure : IsFiniteMeasure sineWeight.measure := by
  constructor
  have he : (Iic (1:LegendreInterval))=univ := by ext x; simp only [mem_Iic,mem_univ,iff_true]; exact x.property.2
  rw [← he,sineWeight_Iic]
  simp [sineCoordinate]

/-- Jacobian pushforward, including the null endpoints: the sine coordinate maps the weighted
measure to Lebesgue measure.
-/
theorem sineCoordinate_measurePreserving :
    MeasurePreserving sineCoordinateEquiv sineWeight.measure volume := by
  constructor
  · exact sineCoordinateEquiv.measurable
  · apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply sineCoordinateEquiv.measurable measurableSet_Iic]
    have he : sineCoordinateEquiv ⁻¹' Iic t=Iic (sineCoordinateIso.symm t) := by
      ext x
      change sineCoordinateIso x ≤ t ↔ x ≤ sineCoordinateIso.symm t
      exact sineCoordinateIso.le_symm_apply.symm
    rw [he,sineWeight_Iic,unitInterval.volume_Iic]
    have hx := sineCoordinateIso.apply_symm_apply t
    exact congrArg (fun x : LegendreInterval => ENNReal.ofReal (x:ℝ)) hx

/-- The unitary change of variables, initially in shifted Legendre coordinates
s=(1-cos(πt))/2.
-/
def sineUnitary : LegendreSpace ≃ₗᵢ[ℝ] LegendreSpace :=
  (Continuum.measureUnitary sineCoordinateEquiv sineCoordinate_measurePreserving).trans sineWeight.equiv

end
end PersymmetricExtremals.Chains.SineContinuum
