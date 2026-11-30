import PersymmetricExtremals.Chains.Green.SpectralCoordinates
import PersymmetricExtremals.Operators.Realization.StaticShiftGeneral
import Mathlib.Analysis.Matrix.Order

/-! Contractivity.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open PersymmetricExtremals.Operators Matrix
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- A contractive Jacobi matrix makes both pencils `1 - J` and `1 + J` positive definite. -/
theorem pencils_of_contractive (h : PersymmetricExtremals.Operators.opNorm J.matrix < 1) :
    (1-J.matrix).PosDef ∧ (1+J.matrix).PosDef := by
  have hx (x : ℝ) (hx : x ∈ spectrum ℝ J.matrix) : |x| < 1 := by
    have he := PersymmetricExtremals.Operators.eval_abs_le_opNorm Polynomial.X J.matrix J.matrix_isHermitian x hx
    simp only [Polynomial.aeval_X, Polynomial.eval_X] at he
    exact he.trans_lt h
  constructor
  · have hp := J.affine_posDef 1 (-1) (fun x hs => by
      have hh := (abs_lt.mp (hx x hs)).2; linarith)
    simpa [Matrix.scalar, sub_eq_add_neg] using hp
  · have hp := J.affine_posDef 1 1 (fun x hs => by
      have hh := (abs_lt.mp (hx x hs)).1; linarith)
    simpa [Matrix.scalar] using hp

/-- The bound `PersymmetricExtremals.Operators.opNorm J.matrix < 1`. -/
theorem contractive_of_pencils (hm : (1-J.matrix).PosDef) (hp : (1+J.matrix).PosDef) :
    PersymmetricExtremals.Operators.opNorm J.matrix < 1 := by
  let B := PersymmetricExtremals.Operators.SpectralBasis.ofHermitian J.matrix J.matrix_isHermitian
  have hq : Function.Injective B.Q.mulVec := by
    intro x y he
    have hh := congrArg (fun v => B.Qᵀ*ᵥv) he
    simpa [Matrix.mulVec_mulVec, B.transpose_mul] using hh
  have hc (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.PosDef) : (B.coordinates A).PosDef := by
    simpa only [SpectralBasis.coordinates, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same hq
  have hm' := hc _ hm
  have hp' := hc _ hp
  have hb : B.coordinates J.matrix = Matrix.diagonal B.eigenvalues := B.diagonalize
  rw [SpectralCoordinates.coordinates_sub, SpectralCoordinates.coordinates_one, hb,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posDef_diagonal_iff] at hm'
  have he : B.coordinates (1+J.matrix) = Matrix.diagonal (fun i => 1+B.eigenvalues i) := by
    simp only [SpectralBasis.coordinates, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      B.transpose_mul, B.diagonalize]
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
  rw [he, Matrix.posDef_diagonal_iff] at hp'
  have hn := PersymmetricExtremals.Operators.opNorm_aeval_eq Polynomial.X J.matrix J.matrix_isHermitian
  simp only [Polynomial.aeval_X, Polynomial.eval_X] at hn
  rw [hn, pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)]
  intro i
  change ‖B.eigenvalues i‖ < 1
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hm' i, hp' i]

end
end PersymmetricExtremals.Chains.Jacobi
