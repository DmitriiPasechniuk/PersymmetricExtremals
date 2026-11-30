import PersymmetricExtremals.Chains.SineContinuum.RealLineMeasure

/-! The unitary between `L²(ℝ)` and `L²(0, 1)` induced by the sine coordinate.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace
set_option backward.isDefEq.respectTransparency false

/-- Pullback along the inverse coordinate. Endpoints have zero measure. -/
def realLinePullback : Lp ℝ 2 realLineWeight.measure ≃ₗᵢ[ℝ] Continuum.FeatureSpace :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ T_interval T_interval_measurePreserving) (by
      intro f
      refine ⟨Lp.compMeasurePreserving (fun t : LegendreInterval => X t)
        X_interval_measurePreserving f,?_⟩
      change Lp.compMeasurePreserving T_interval T_interval_measurePreserving
        (Lp.compMeasurePreserving (fun t : LegendreInterval => X t)
          X_interval_measurePreserving f)=f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hi : ((fun t : LegendreInterval => X t) ∘ T_interval)=id := by
        funext x
        exact X_T x
      simp only [hi,Lp.compMeasurePreserving_id_apply])

/-- The identity `realLinePullback.symm f=Lp.compMeasurePreserving (fun t : LegendreInterval => X
t) X_interval_measurePreserving f`.
-/
theorem realLinePullback_symm (f : Continuum.FeatureSpace) :
    realLinePullback.symm f=Lp.compMeasurePreserving (fun t : LegendreInterval => X t)
      X_interval_measurePreserving f := by
  apply realLinePullback.injective
  rw [realLinePullback.apply_symm_apply]
  change f=Lp.compMeasurePreserving T_interval T_interval_measurePreserving
    (Lp.compMeasurePreserving (fun t : LegendreInterval => X t) X_interval_measurePreserving f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hi : ((fun t : LegendreInterval => X t) ∘ T_interval)=id := funext X_T
  simp only [hi,Lp.compMeasurePreserving_id_apply]

/-- The unitary from `L²(ℝ)` to `L²(0, 1)` induced by the sine coordinate. -/
def realLineUnitary : Continuum.FeatureSpace ≃ₗᵢ[ℝ] LegendreSpace :=
  realLinePullback.symm.trans realLineWeight.equiv

/-- The identity `realLineUnitary f=ᵐ[volume] (fun t : LegendreInterval => f (X
t)/√(SineJacobi.phi t))`.
-/
theorem realLineUnitary_ae (f : Continuum.FeatureSpace) :
    realLineUnitary f=ᵐ[volume] (fun t : LegendreInterval => f (X t)/√(SineJacobi.phi t)) := by
  have hc := realLineWeight.base_ac.ae_eq
    (Lp.coeFn_compMeasurePreserving f X_interval_measurePreserving)
  have hm := realLineWeight.mul_ae (realLinePullback.symm f)
  rw [realLinePullback_symm] at hm
  filter_upwards [hm,hc] with t hm hc
  change realLineWeight.mul (realLinePullback.symm f) t=_
  rw [realLinePullback_symm,hm,hc]
  simp only [Function.comp_def,realLineWeight,div_eq_mul_inv,mul_comm]

/-- The identity `realLineUnitary.symm f=ᵐ[volume] (fun x => √(SineJacobi.phi (T x))*f
(T_interval x))`.
-/
theorem realLineUnitary_symm_ae (f : LegendreSpace) :
    realLineUnitary.symm f=ᵐ[volume] (fun x => √(SineJacobi.phi (T x))*f (T_interval x)) := by
  let g := realLineWeight.equiv.symm f
  have hg : g=ᵐ[realLineWeight.measure] (fun t => f t/realLineWeight.w t) := by
    apply realLineWeight.weight_ac.ae_eq
    have hm := realLineWeight.mul_ae g
    have he : realLineWeight.mul g=f := realLineWeight.equiv.apply_symm_apply f
    rw [he] at hm
    filter_upwards [hm,realLineWeight.nonzero] with t hm hn
    exact (eq_div_iff hn).mpr (by simpa only [mul_comm] using hm.symm)
  have hc := T_interval_measurePreserving.quasiMeasurePreserving.ae_eq_comp hg
  have hp := Lp.coeFn_compMeasurePreserving g T_interval_measurePreserving
  filter_upwards [hp,hc] with x hp hc
  change Lp.compMeasurePreserving T_interval T_interval_measurePreserving g x=_
  rw [hp,hc]
  simp only [Function.comp_def,realLineWeight,T_interval,div_inv_eq_mul,mul_comm]

end
end PersymmetricExtremals.Chains.SineContinuum
