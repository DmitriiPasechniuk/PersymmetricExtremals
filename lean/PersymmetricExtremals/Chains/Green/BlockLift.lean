import PersymmetricExtremals.Chains.Green.Cholesky
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The inverse of the lifted pencil.
-/
namespace PersymmetricExtremals.Chains.Centering
noncomputable section
open Polynomial Matrix
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

/-- The symmetric block matrix `[[0, B], [Bᵀ, 0]]`.
-/
def blockLift (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fromBlocks 0 B Bᵀ 0

/-- The identity `x • 1-blockLift B = fromBlocks (x • 1) (-B) (-Bᵀ) (x • 1)`. -/
theorem blockLift_pencil (B : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) :
    x • 1-blockLift B = fromBlocks (x • 1) (-B) (-Bᵀ) (x • 1) := by ext i j; cases i <;> cases j <;> simp [blockLift, Matrix.one_apply, fromBlocks]

/-- The inverse of the lifted pencil. Its upper-left block is the Schur inverse.

The identity `(1-blockLift B)⁻¹ = fromBlocks (1-B*Bᵀ)⁻¹ ((1-B*Bᵀ)⁻¹*B) (Bᵀ*(1-B*Bᵀ)⁻¹)
(1+Bᵀ*(1-B*Bᵀ)⁻¹*B)`.
-/
theorem blockLift_green (B : Matrix (Fin N) (Fin N) ℝ)
    (h : IsUnit (1-B*Bᵀ).det) :
    (1-blockLift B)⁻¹ =
      fromBlocks (1-B*Bᵀ)⁻¹ ((1-B*Bᵀ)⁻¹*B)
        (Bᵀ*(1-B*Bᵀ)⁻¹) (1+Bᵀ*(1-B*Bᵀ)⁻¹*B) := by
  rw [show (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) = (1:ℝ) • 1 by simp,
    blockLift_pencil]
  apply inv_eq_left_inv
  rw [fromBlocks_multiply]
  simp only [one_smul]
  have he := nonsing_inv_mul _ h
  have htl : (1-B*Bᵀ)⁻¹*1 + ((1-B*Bᵀ)⁻¹*B)*(-Bᵀ) = 1 := by
    convert he using 1; noncomm_ring
  have hbl : (Bᵀ*(1-B*Bᵀ)⁻¹)*1 + (1+Bᵀ*(1-B*Bᵀ)⁻¹*B)*(-Bᵀ) = 0 := by
    have hh := congrArg (fun A => Bᵀ*A) he
    simp only [mul_one] at hh
    calc
      _ = Bᵀ*((1-B*Bᵀ)⁻¹*(1-B*Bᵀ))-Bᵀ := by noncomm_ring
      _ = 0 := by rw [hh]; simp
  rw [htl, hbl]
  convert fromBlocks_one using 1; noncomm_ring

end
end PersymmetricExtremals.Chains.Centering
