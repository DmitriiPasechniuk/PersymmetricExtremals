import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeResolventSeries
import PersymmetricExtremals.Chains.SineContinuum.CanonicalOperator

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Polynomial Real
open scoped InnerProductSpace

noncomputable section

/-- The natural self-adjoint Legendre operator in the affine probability coordinate. -/
def canonicalLegendreOperator : LegendreSpace →ₗ.[ℝ] LegendreSpace :=
  unboundedDiagonalOperator legendreHilbertBasis (fun j : ℕ => (j:ℝ)*(j+1))

/-- The Legendre operator shifted by `+1/4`. -/
def canonicalLegendreShiftedOperator : LegendreSpace →ₗ.[ℝ] LegendreSpace :=
  unboundedDiagonalOperator legendreHilbertBasis (fun j : ℕ => (j:ℝ)*(j+1)+1/4)

/-- The bounded resolvent at `-1/4`. -/
def canonicalLegendreResolvent : LegendreSpace →L[ℝ] LegendreSpace :=
  diagonalOperator legendreHilbertBasis (fun j : ℕ => ((j:ℝ)*(j+1)+1/4)⁻¹)

private theorem legendre_shift_pos (j : ℕ) : 0 < (j:ℝ)*(j+1)+1/4 := by positivity

private theorem legendre_resolvent_summable : Summable (fun j : ℕ => |((j:ℝ)*(j+1)+1/4)⁻¹|) := by
  have he (j : ℕ) : ((j:ℝ)*(j+1)+1/4)⁻¹ = π^2/2*referenceEigenvalue j := by
    rw [referenceEigenvalue_eq]
    have hj : (j:ℝ)+1/2 ≠ 0 := by positivity
    field_simp [(legendre_shift_pos j).ne',pi_ne_zero,hj]
    ring
  have ha (j : ℕ) : |((j:ℝ)*(j+1)+1/4)⁻¹|=((j:ℝ)*(j+1)+1/4)⁻¹ :=
    abs_of_nonneg (inv_nonneg.2 (legendre_shift_pos j).le)
  simp_rw [ha]
  simpa only [he] using canonicalReference_sum.summable.mul_left (π^2/2)

theorem canonicalLegendreResolvent_basis (j : ℕ) :
    canonicalLegendreResolvent (legendreHilbertBasis j) =
      ((j:ℝ)*(j+1)+1/4)⁻¹ • legendreHilbertBasis j :=
  diagonalOperator_basis legendreHilbertBasis legendre_resolvent_summable j

private theorem canonicalLegendreResolvent_repr (f : LegendreSpace) (j : ℕ) :
    legendreHilbertBasis.repr (canonicalLegendreResolvent f) j =
      ((j:ℝ)*(j+1)+1/4)⁻¹*legendreHilbertBasis.repr f j := by
  simp only [legendreHilbertBasis.repr_apply_apply]
  have h := (diagonalOperator_positive legendreHilbertBasis legendre_resolvent_summable
    (fun j => (inv_nonneg.2 (legendre_shift_pos j).le))).isSymmetric (legendreHilbertBasis j) f
  change ⟪canonicalLegendreResolvent (legendreHilbertBasis j),f⟫_ℝ=
    ⟪legendreHilbertBasis j,canonicalLegendreResolvent f⟫_ℝ at h
  rw [← h,canonicalLegendreResolvent_basis,real_inner_smul_left]

theorem canonicalLegendreResolvent_mem_domain (f : LegendreSpace) :
    canonicalLegendreResolvent f ∈ canonicalLegendreShiftedOperator.domain := by
  refine ⟨f,?_⟩
  intro j
  rw [canonicalLegendreResolvent_repr,← mul_assoc,mul_inv_cancel₀ (legendre_shift_pos j).ne',one_mul]

theorem canonicalLegendreShiftedOperator_resolvent (f : LegendreSpace) :
    canonicalLegendreShiftedOperator ⟨canonicalLegendreResolvent f, canonicalLegendreResolvent_mem_domain f⟩=f := by
  apply UnboundedDiagonalGraph.unique (unboundedDiagonalOperator_graph legendreHilbertBasis
    (fun j : ℕ => (j:ℝ)*(j+1)+1/4) _)
  intro j
  rw [canonicalLegendreResolvent_repr,← mul_assoc,mul_inv_cancel₀ (legendre_shift_pos j).ne',one_mul]

theorem canonicalLegendreResolvent_shiftedOperator (f : canonicalLegendreShiftedOperator.domain) :
    canonicalLegendreResolvent (canonicalLegendreShiftedOperator f)=(f:LegendreSpace) := by
  apply legendreHilbertBasis.repr.injective
  ext j
  have h := unboundedDiagonalOperator_graph legendreHilbertBasis (fun n : ℕ => (n:ℝ)*(n+1)+1/4) f j
  change legendreHilbertBasis.repr (canonicalLegendreShiftedOperator f) j =
    ((j:ℝ)*(j+1)+1/4)*legendreHilbertBasis.repr (f:LegendreSpace) j at h
  rw [canonicalLegendreResolvent_repr,h,← mul_assoc,inv_mul_cancel₀ (legendre_shift_pos j).ne',one_mul]

theorem canonicalLegendreShiftedOperator_domain :
    canonicalLegendreShiftedOperator.domain=canonicalLegendreOperator.domain := by
  ext f
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g-(1/4:ℝ) • f,?_⟩
    intro n
    simp only [map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [hg n]
    ring
  · rintro ⟨g,hg⟩
    refine ⟨g+(1/4:ℝ) • f,?_⟩
    intro n
    simp only [map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hg n]
    ring

theorem canonicalLegendreShiftedOperator_apply {f : LegendreSpace}
    (h : f ∈ canonicalLegendreShiftedOperator.domain) :
    canonicalLegendreShiftedOperator ⟨f,h⟩ =
      canonicalLegendreOperator ⟨f,canonicalLegendreShiftedOperator_domain ▸ h⟩ + (1/4:ℝ) • f := by
  apply legendreHilbertBasis.repr.injective
  ext j
  rw [map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hShift : legendreHilbertBasis.repr (canonicalLegendreShiftedOperator ⟨f,h⟩) j =
      ((j:ℝ)*(j+1)+1/4)*legendreHilbertBasis.repr f j :=
    unboundedDiagonalOperator_graph legendreHilbertBasis (fun n : ℕ => (n:ℝ)*(n+1)+1/4) ⟨f,h⟩ j
  have h₀ : legendreHilbertBasis.repr (canonicalLegendreOperator ⟨f,canonicalLegendreShiftedOperator_domain ▸ h⟩) j =
      (j:ℝ)*(j+1)*legendreHilbertBasis.repr f j :=
    unboundedDiagonalOperator_graph legendreHilbertBasis (fun n : ℕ => (n:ℝ)*(n+1))
      ⟨f,canonicalLegendreShiftedOperator_domain ▸ h⟩ j
  rw [hShift,h₀]
  ring

/-- The exact ordinary Legendre differential expression in the symmetric variable. -/
theorem canonicalLegendre_equation (j : ℕ) (z : ℝ) :
    -deriv (fun z => (1-z^2)*deriv (legendre j) z) z=(j:ℝ)*(j+1)*legendre j z := by
  let A : Polynomial ℝ := (Polynomial.X-Polynomial.X^2)*(shifted j).derivative
  have hA : A.derivative=-(C ((j:ℝ)*(j+1))*shifted j) :=
    eq_neg_of_add_eq_zero_left (shifted_sturm j)
  have h (y : ℝ) : (1-y^2)*deriv (legendre j) y=-2*A.eval ((1-y)/2) := by
    rw [(legendre_derivative j y).deriv]
    unfold A legendre₁
    simp only [eval_mul,eval_sub,eval_X,eval_pow]
    ring
  have hDer := (((A.hasDerivAt ((1-z)/2)).comp z
    (((hasDerivAt_id z).const_sub 1).div_const 2)).const_mul (-2))
  have hEq : deriv (fun y => -2*A.eval ((1-y)/2)) z=A.derivative.eval ((1-z)/2) := by
    have hDer' : HasDerivAt (fun y => -2*A.eval ((1-y)/2))
        (-2*(A.derivative.eval ((1-z)/2)*(-1/2))) z := hDer
    rw [hDer'.deriv]
    ring
  simp_rw [h]
  rw [hEq,hA,eval_neg,eval_mul,eval_C,neg_neg,legendre]

/-- Spectral diagonal of the bounded inverse, in the symmetric
  `z` coordinate. Here the normalized representatives are `√(j+1/2) Pⱼ`. -/
theorem canonicalLegendreResolvent_hasSum (p : UnitPoint) :
    HasSum (fun j : ℕ => ⟪legendreHilbertBasis j,canonicalLegendreResolvent (legendreHilbertBasis j)⟫_ℝ*
      (sqrt ((j:ℝ)+1/2)*legendre j (1-2*(p:ℝ)))^2)
      (2*bridgeDiagonal canonicalBridgeMeasure (1/4) p) := by
  convert canonicalLegendre_resolvent_diagonal p using 1
  ext j
  rw [canonicalLegendreResolvent_basis,real_inner_smul_right,real_inner_self_eq_norm_sq,
    legendreHilbertBasis.orthonormal.norm_eq_one,one_pow,mul_one,mul_pow,sq_sqrt (by positivity)]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
