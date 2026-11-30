import PersymmetricExtremals.Chains.Green.Lift

/-! The grouped inverse identity.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open Polynomial Polynomial.Chebyshev Matrix
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- The grouped inverse identity.

The identity `J.lift.green.submatrix (Centering.interleave N) (Centering.interleave N) =
fromBlocks ((2:ℝ) • J.green) (((2:ℝ) • J.green)*J.cholesky) (J.choleskyᵀ*((2:ℝ) • J.green))
(1+J.choleskyᵀ*((2:ℝ) • J.green)*J.cholesky)`.
-/
theorem lift_grouped_green (h : (1+J.matrix).PosDef) (hm : (1-J.matrix).PosDef) :
    J.lift.green.submatrix (Centering.interleave N) (Centering.interleave N) =
      fromBlocks ((2:ℝ) • J.green) (((2:ℝ) • J.green)*J.cholesky)
        (J.choleskyᵀ*((2:ℝ) • J.green)) (1+J.choleskyᵀ*((2:ℝ) • J.green)*J.cholesky) := by
  have hs : 1-J.cholesky*J.choleskyᵀ = (1/2:ℝ) • (1-J.matrix) := by
    rw [J.cholesky_factor h]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hp : (1-J.cholesky*J.choleskyᵀ).PosDef := by
    rw [hs]; exact hm.smul (by norm_num)
  have hi : (1-J.cholesky*J.choleskyᵀ)⁻¹ = (2:ℝ) • J.green := by
    rw [hs]
    let := invertibleOfNonzero (by norm_num : (1/2:ℝ) ≠ 0)
    rw [Matrix.inv_smul (1-J.matrix) (1/2:ℝ) (isUnit_iff_ne_zero.mpr hm.det_pos.ne')]
    norm_num [green]
  rw [green, ← Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_sub, Pi.sub_apply]
  rw [Matrix.submatrix_one _ (Centering.interleave N).injective, J.lift_grouped_matrix,
    Centering.blockLift_green _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), hi]

/-- The identity `J.lift.green (Centering.interleave N (Sum.inl i)) (Centering.interleave N
(Sum.inl j)) = 2*J.green i j`.
-/
theorem lift_green_odd (h : (1+J.matrix).PosDef) (hm : (1-J.matrix).PosDef) (i j : Fin N) :
    J.lift.green (Centering.interleave N (Sum.inl i))
      (Centering.interleave N (Sum.inl j)) = 2*J.green i j := by
  have he := congrArg (fun A => A (Sum.inl i) (Sum.inl j)) (J.lift_grouped_green h hm)
  simpa using he

end
end PersymmetricExtremals.Chains.Jacobi
