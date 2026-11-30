import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeLegendreSpectrum
import PersymmetricExtremals.Chains.SineContinuum.CanonicalDensity

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial Continuum StringMeasure Set Real
open scoped Interval

noncomputable section

/-- The weighted numerator of the displayed unit mode, extended
polynomially to the two endpoints. -/
def canonicalBridgeWeightedMode (j : ℕ) (p : ℝ) : ℝ :=
  (2*canonicalBridgeModeScale j)*(canonicalBridgeModeNumerator j).eval p

theorem canonicalBridgeWeightedMode_zero (j : ℕ) : canonicalBridgeWeightedMode j 0 = 0 := by
  simp [canonicalBridgeWeightedMode,canonicalBridgeModeNumerator]

theorem canonicalBridgeWeightedMode_one (j : ℕ) : canonicalBridgeWeightedMode j 1 = 0 := by
  simp [canonicalBridgeWeightedMode,canonicalBridgeModeNumerator]

theorem canonicalBridgeWeightedMode_eq (j : ℕ) (p : UnitPoint) :
    canonicalBridgeWeightedMode j p = bridgeWeight p*canonicalBridgeModeValue j p := by
  have hw : bridgeWeight p^2 = (p:ℝ)*(1-(p:ℝ)) :=
    sq_sqrt (mul_nonneg p.property.1.le (sub_nonneg.2 p.property.2.le))
  unfold canonicalBridgeWeightedMode canonicalBridgeModeNumerator canonicalBridgeModeValue
  simp only [eval_mul,eval_sub,eval_X,eval_pow,eval_C]
  rw [pow_two,← mul_one_sub,← hw]
  ring

theorem canonicalBridgeWeightedMode_equation {j : ℕ} (hj : 0<j) (p : UnitPoint) :
    -deriv (deriv (canonicalBridgeWeightedMode j)) p =
      canonicalBridgeWeightedMode j p/
        ((1/((j:ℝ)*(j+1)))*bridgeWeight p^2) := by
  let A := canonicalBridgeModeNumerator j
  let r := canonicalBridgeModeScale j
  let d := canonicalBridgeDegree j
  let P := shifted j
  let w := bridgeWeight p
  have hd : 0<d := canonicalBridgeDegree_pos hj
  have hw : 0<w := bridgeWeight_pos p.property
  have hwSq : w^2 = (p:ℝ)*(1-(p:ℝ)) :=
    sq_sqrt (mul_nonneg p.property.1.le (sub_nonneg.2 p.property.2.le))
  have hN₁ : A.derivative = C (d/2)*P := canonicalBridgeModeNumerator_derivative j
  have hN₂ : A.derivative.derivative = C (d/2)*P.derivative := by
    rw [hN₁,derivative_mul,derivative_C,zero_mul,zero_add]
  have h₁ : deriv (canonicalBridgeWeightedMode j) =
      fun s => (2*r)*A.derivative.eval s := by
    funext s
    exact ((A.hasDerivAt s).const_mul (2*r)).deriv
  rw [h₁,((A.derivative.hasDerivAt (p:ℝ)).const_mul (2*r)).deriv,
    hN₂,eval_mul,eval_C]
  have hA : A.eval (p:ℝ) = (-1/2)*w^2*P.derivative.eval (p:ℝ) := by
    unfold A canonicalBridgeModeNumerator
    simp only [eval_mul,eval_sub,eval_X,eval_pow,eval_C]
    rw [pow_two,← mul_one_sub,← hwSq]
  change -(2*r*((d/2)*P.derivative.eval (p:ℝ))) =
    (2*r)*A.eval (p:ℝ)/((1/d)*w^2)
  rw [hA]
  field_simp [hd.ne',hw.ne']

/-- The canonical density's eigenvalue ratios give the same string
levels after the article's factor (h=1/4). -/
theorem canonicalBridge_density_ratio {j : ℕ} (hj : 0<j) :
    canonicalDensity.eigenvalue j/(canonicalDensity.eigenvalue 0-canonicalDensity.eigenvalue j) =
      1/(4*(j:ℝ)*(j+1)) := by
  let d := canonicalBridgeDegree j
  let Q := π^2*((j:ℝ)+1/2)^2
  let b := π^2/4
  have hd : 0<d := canonicalBridgeDegree_pos hj
  have hb : 0<b := by unfold b; positivity
  have he : Q-b = π^2*d := by unfold Q b d canonicalBridgeDegree; ring
  have hπ : 0<π^2 := pow_pos pi_pos _
  have hdiff : 0<Q-b := he ▸ mul_pos hπ hd
  have hQ : 0<Q := by linarith only [hb,hdiff]
  have h₀ : canonicalDensity.eigenvalue 0 = 2/b := by
    rw [canonicalDensity_eigenvalue,referenceEigenvalue_eq,Nat.cast_zero]
    change 2/(π^2*((0:ℝ)+1/2)^2) = 2/(π^2/4)
    congr 1
    ring
  have hj₁ : canonicalDensity.eigenvalue j = 2/Q := by
    rw [canonicalDensity_eigenvalue,referenceEigenvalue_eq]
  have hsub : 2/b-2/Q = 2*(Q-b)/(b*Q) := by
    field_simp [hb.ne',hQ.ne']
  rw [h₀,hj₁,hsub]
  have hdFactor : 4*(j:ℝ)*(j+1) = 4*d := by unfold d canonicalBridgeDegree; ring
  rw [hdFactor]
  rw [he]
  have hn : b = π^2/4 := rfl
  rw [hn]
  field_simp [hb.ne',hQ.ne',hπ.ne',hd.ne',pi_ne_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
