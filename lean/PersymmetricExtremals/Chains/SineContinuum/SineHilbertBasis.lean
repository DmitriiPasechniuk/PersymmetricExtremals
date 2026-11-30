import PersymmetricExtremals.Chains.SineContinuum.SineCoordinate
import PersymmetricExtremals.Chains.Continuum.UnboundedDiagonal
import PersymmetricExtremals.Chains.SineContinuum.LegendreHilbertBasis

/-! The no-logarithm endpoint realization, specified by the full diagonal basis domain.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Real Set MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace
set_option backward.isDefEq.respectTransparency false

/-- The complete sine--Legendre Hilbert basis in Lebesgue L²(0,1). -/
def sineHilbertBasis : HilbertBasis ℕ ℝ LegendreSpace :=
  HilbertBasis.ofRepr (sineUnitary.symm.trans legendreHilbertBasis.repr)

/-- The identity `sineHilbertBasis n=sineUnitary (legendreHilbertBasis n)`. -/
theorem sineHilbertBasis_apply (n : ℕ) : sineHilbertBasis n=sineUnitary (legendreHilbertBasis n) := rfl

/-- The identity `sineUnitary f=ᵐ[volume] (fun t : LegendreInterval => √(sineJacobian t)*f
(sineCoordinateEquiv t))`.
-/
theorem sineUnitary_ae (f : LegendreSpace) :
    sineUnitary f=ᵐ[volume] (fun t : LegendreInterval =>
      √(sineJacobian t)*f (sineCoordinateEquiv t)) := by
  let g := Continuum.measureUnitary sineCoordinateEquiv sineCoordinate_measurePreserving f
  have hg := sineWeight.base_ac.ae_eq
    (Continuum.measureUnitary_ae sineCoordinateEquiv sineCoordinate_measurePreserving f)
  filter_upwards [sineWeight.mul_ae g,hg] with t hm hg
  change sineWeight.mul g t=_
  rw [hm,hg]
  rfl

/-- The identity `normalizedLegendre n=ᵐ[volume] (fun t : LegendreInterval =>
√(2*(n:ℝ)+1)*(shifted n).eval (t:ℝ))`.
-/
theorem normalizedLegendre_ae (n : ℕ) : normalizedLegendre n=ᵐ[volume]
    (fun t : LegendreInterval => √(2*(n:ℝ)+1)*(shifted n).eval (t:ℝ)) := by
  filter_upwards [Lp.coeFn_smul √(2*(n:ℝ)+1) (polynomialL2 (shifted n)),
    polynomialL2_ae (shifted n)] with t hs hp
  change (√(2*(n:ℝ)+1) • polynomialL2 (shifted n)) t=_
  rw [hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hp]

/-- The identity `√(sineJacobian
t)*√(2*(n:ℝ)+1)=√(π*((n:ℝ)+1/2))*PersymmetricExtremals.Operators.SineJacobi.profileWeight t`.
-/
theorem sineWeight_normalization (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    √(sineJacobian t)*√(2*(n:ℝ)+1)=√(π*((n:ℝ)+1/2))*PersymmetricExtremals.Operators.SineJacobi.profileWeight t := by
  have hs : 0 < sin (π*t) := (sqrt_pos.mp (PersymmetricExtremals.Operators.SineJacobi.profileWeight_pos ht))
  have h₁ : 0 ≤ 2*(n:ℝ)+1 := by positivity
  have h₂ : 0 ≤ π*((n:ℝ)+1/2) := by positivity
  have hsq : (√(sineJacobian t)*√(2*(n:ℝ)+1))^2=
      (√(π*((n:ℝ)+1/2))*PersymmetricExtremals.Operators.SineJacobi.profileWeight t)^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (sineJacobian_positive ht).le,sq_sqrt h₁,sq_sqrt h₂]
    rw [show PersymmetricExtremals.Operators.SineJacobi.profileWeight t^2=sin (π*t) from sq_sqrt hs.le]
    dsimp [sineJacobian]
    ring
  nlinarith [mul_nonneg (sqrt_nonneg (sineJacobian t)) (sqrt_nonneg (2*(n:ℝ)+1)),
    mul_nonneg (sqrt_nonneg (π*((n:ℝ)+1/2))) (PersymmetricExtremals.Operators.SineJacobi.profileWeight_pos ht).le]

/-- The basis vectors have the printed representatives.

The identity `sineHilbertBasis n=ᵐ[volume] (fun t : LegendreInterval => upsilon n t)`.
-/
theorem sineHilbertBasis_ae (n : ℕ) : sineHilbertBasis n=ᵐ[volume]
    (fun t : LegendreInterval => upsilon n t) := by
  have hp := sineWeight.base_ac.ae_eq
    (sineCoordinate_measurePreserving.quasiMeasurePreserving.ae_eq_comp (normalizedLegendre_ae n))
  rw [sineHilbertBasis_apply,legendreHilbertBasis_apply]
  filter_upwards [sineUnitary_ae (normalizedLegendre n),hp,interval_interior_ae] with t hu hp ht
  simp only [Function.comp_def] at hp
  rw [hu,hp]
  rw [show (sineCoordinateEquiv t:ℝ)=sineCoordinate t from sineCoordinateIso_apply t,
    ← mul_assoc,sineWeight_normalization n ht]
  rfl

end
end PersymmetricExtremals.Chains.SineContinuum
