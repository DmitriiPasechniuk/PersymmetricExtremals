import PersymmetricExtremals.Finite.GroundState

namespace PersymmetricExtremals.Finite

open Chains Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The matrix of the printed network form. -/
def networkMatrix (J : Jacobi (n + 1)) (hJ : J.Irreducible) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal (groundState J hJ) * (1 - J.matrix) * diagonal (groundState J hJ)

theorem networkMatrix_quadratic (J : Jacobi (n + 1)) (hJ : J.Irreducible) (psi : Fin (n + 1) → ℝ) :
    psi ⬝ᵥ (networkMatrix J hJ *ᵥ psi) = networkQuadratic J (groundState J hJ) psi := by
  rw [← groundForm_eq_network J _ psi (groundState_mulVec J hJ)]
  let D := diagonal (groundState J hJ)
  have hD : D.transpose = D := Matrix.diagonal_transpose _
  change psi ⬝ᵥ ((D * (1 - J.matrix) * D) *ᵥ psi) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  nth_rw 1 [← hD]
  rw [dotProduct_transpose_mulVec, dotProduct_comm]
  have hmv : D *ᵥ psi = fun i => groundState J hJ i * psi i := by
    funext i
    exact Matrix.mulVec_diagonal (groundState J hJ) psi i
  rw [hmv]
  rfl

private theorem ground_diagonal_isUnit_det (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    IsUnit (diagonal (groundState J hJ)).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (groundState_pos J hJ i).ne')

theorem networkMatrix_conjugacy (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    let D := diagonal (groundState J hJ)
    1 - J.matrix = D⁻¹ * networkMatrix J hJ * D⁻¹ := by
  let D := diagonal (groundState J hJ)
  have hD := ground_diagonal_isUnit_det J hJ
  change _ = D⁻¹ * (D * (1 - J.matrix) * D) * D⁻¹
  symm
  calc
    _ = (D⁻¹ * D) * (1 - J.matrix) * (D * D⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hD, Matrix.nonsing_inv_mul _ hD, one_mul, mul_one]

theorem networkMatrix_inverse (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    let D := diagonal (groundState J hJ)
    J.green = D * (networkMatrix J hJ)⁻¹ * D := by
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diagonal (groundState J hJ)
  have hD : IsUnit D.det := ground_diagonal_isUnit_det J hJ
  change J.green = D * (D * (1 - J.matrix) * D)⁻¹ * D
  simp only [Matrix.mul_inv_rev, Chains.Jacobi.green]
  symm
  calc
    _ = (D * D⁻¹) * (1 - J.matrix)⁻¹ * (D⁻¹ * D) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hD, Matrix.nonsing_inv_mul _ hD, one_mul, mul_one]

end
end PersymmetricExtremals.Finite
