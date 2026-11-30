import PersymmetricExtremals.Chains.Green.Positivity
import PersymmetricExtremals.Operators.Spectral.Basis

/-! Spectral Coordinates.
-/
namespace PersymmetricExtremals.Chains.SpectralCoordinates
noncomputable section
open PersymmetricExtremals.Operators Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {H : Matrix d d ℝ} (B : SpectralBasis H)

/-- The identity `B.coordinates 1 = 1`. -/
theorem coordinates_one : B.coordinates 1 = 1 := by simp [SpectralBasis.coordinates, B.transpose_mul]

/-- The identity `B.coordinates (A-C) = B.coordinates A-B.coordinates C`. -/
theorem coordinates_sub (A C : Matrix d d ℝ) :
    B.coordinates (A-C) = B.coordinates A-B.coordinates C := by simp [SpectralBasis.coordinates, Matrix.mul_sub, Matrix.sub_mul]

/-- The identity `B.coordinates A⁻¹ = (B.coordinates A)⁻¹`. -/
theorem coordinates_inv (A : Matrix d d ℝ) : B.coordinates A⁻¹ = (B.coordinates A)⁻¹ := by
  simp only [SpectralBasis.coordinates, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv B.transpose_mul, Matrix.inv_eq_left_inv B.mul_transpose]
  simp [Matrix.mul_assoc]

/-- The identity `Matrix.trace (B.coordinates A) = Matrix.trace A`. -/
theorem coordinates_trace (A : Matrix d d ℝ) : Matrix.trace (B.coordinates A) = Matrix.trace A := by rw [SpectralBasis.coordinates, Matrix.trace_mul_cycle, B.mul_transpose, Matrix.one_mul]

/-- The identity `B.coordinates (1-H)⁻¹ = Matrix.diagonal (fun i => (1-B.eigenvalues i)⁻¹)`. -/
theorem coordinates_resolvent (h : ∀ i, 1-B.eigenvalues i ≠ 0) : B.coordinates (1-H)⁻¹ =
    Matrix.diagonal (fun i => (1-B.eigenvalues i)⁻¹) := by
  rw [coordinates_inv, coordinates_sub, coordinates_one]
  rw [show B.coordinates H = Matrix.diagonal B.eigenvalues from B.diagonalize]
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  apply Matrix.inv_eq_left_inv
  simp [Matrix.diagonal_mul_diagonal, h]

/-- The identity `Matrix.trace (1-H)⁻¹ = ∑ i, (1-B.eigenvalues i)⁻¹`. -/
theorem trace_resolvent (h : ∀ i, 1-B.eigenvalues i ≠ 0) :
    Matrix.trace (1-H)⁻¹ = ∑ i, (1-B.eigenvalues i)⁻¹ := by rw [← coordinates_trace B, coordinates_resolvent B h, Matrix.trace_diagonal]

end
end PersymmetricExtremals.Chains.SpectralCoordinates
