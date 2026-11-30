import PersymmetricExtremals.Chains.Green.LiftContractivity
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace PersymmetricExtremals.Chains.Jacobi

open Matrix PersymmetricExtremals.Operators
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} (J : Jacobi n)

private def evenPart (x : EuclideanSpace ℝ (Fin (2*n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x (Centering.interleave n (Sum.inl i)))

private def oddPart (x : EuclideanSpace ℝ (Fin (2*n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x (Centering.interleave n (Sum.inr i)))

private theorem norm_split (x : EuclideanSpace ℝ (Fin (2*n))) :
    ‖x‖^2 = ‖evenPart x‖^2 + ‖oddPart x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← (Centering.interleave n).sum_comp (fun i => ‖x i‖^2), Fintype.sum_sum_type]
  rfl

private theorem lift_action (x : EuclideanSpace ℝ (Fin (2*n))) :
    evenPart ((Matrix.toEuclideanCLM (𝕜 := ℝ) J.lift.matrix) x) = (Matrix.toEuclideanCLM (𝕜 := ℝ) J.cholesky) (oddPart x) ∧
    oddPart ((Matrix.toEuclideanCLM (𝕜 := ℝ) J.lift.matrix) x) = (Matrix.toEuclideanCLM (𝕜 := ℝ) J.cholesky.transpose) (evenPart x) := by
  let e := Centering.interleave n
  have h (i j : Fin n ⊕ Fin n) : J.lift.matrix (e i) (e j) = Centering.blockLift J.cholesky i j :=
    congrFun (congrFun J.lift_grouped_matrix i) j
  have ha (k : Fin n ⊕ Fin n) :
      (J.lift.matrix *ᵥ (WithLp.ofLp x)) (e k) =
        ∑ j, Centering.blockLift J.cholesky k j * x (e j) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.sum_comp (fun j => J.lift.matrix (e k) j * x j)]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t => t*x (e j)) (h k j)
  constructor
  · ext i
    change WithLp.ofLp ((Matrix.toEuclideanCLM (𝕜 := ℝ) J.lift.matrix) x) (e (Sum.inl i)) =
      WithLp.ofLp ((Matrix.toEuclideanCLM (𝕜 := ℝ) J.cholesky) (oddPart x)) i
    rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, ha, Fintype.sum_sum_type]
    simp [Centering.blockLift, dotProduct, mulVec, oddPart, e]
  · ext i
    change WithLp.ofLp ((Matrix.toEuclideanCLM (𝕜 := ℝ) J.lift.matrix) x) (e (Sum.inr i)) =
      WithLp.ofLp ((Matrix.toEuclideanCLM (𝕜 := ℝ) J.cholesky.transpose) (evenPart x)) i
    rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, ha, Fintype.sum_sum_type]
    simp [Centering.blockLift, dotProduct, mulVec, evenPart, e]

theorem lift_opNorm_eq : opNorm J.lift.matrix = opNorm J.cholesky := by
  let A := (Matrix.toEuclideanCLM (𝕜 := ℝ) J.lift.matrix)
  let B := (Matrix.toEuclideanCLM (𝕜 := ℝ) J.cholesky)
  let C := (Matrix.toEuclideanCLM (𝕜 := ℝ) J.cholesky.transpose)
  change ‖A‖ = ‖B‖
  have hCB : ‖C‖ = ‖B‖ := by
    dsimp [B,C]
    rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM,
      ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  apply le_antisymm
  · apply A.opNorm_le_bound (norm_nonneg B)
    intro x
    obtain ⟨hL, hR⟩ := J.lift_action x
    change evenPart (A x) = B (oddPart x) at hL
    change oddPart (A x) = C (evenPart x) at hR
    have hb := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (oddPart x)) 2
    have hc := pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm (evenPart x)) 2
    rw [hCB] at hc
    have hsq : ‖A x‖^2 ≤ (‖B‖*‖x‖)^2 := by
      rw [norm_split (A x), hL, hR, mul_pow, norm_split x]
      nlinarith only [hb, hc]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · apply B.opNorm_le_bound (norm_nonneg A)
    intro y
    let x : EuclideanSpace ℝ (Fin (2*n)) := WithLp.toLp 2 (fun i =>
      Sum.elim (fun _ => 0) (fun j => y j) ((Centering.interleave n).symm i))
    have hz : evenPart x = 0 := by ext i; simp [evenPart, x]
    have hy : oddPart x = y := by ext i; simp [oddPart, x]
    have hxy : ‖x‖^2 = ‖y‖^2 := by rw [norm_split x, hz, hy]; simp
    have hx : ‖x‖ = ‖y‖ := le_antisymm
      (le_of_sq_le_sq hxy.le (norm_nonneg _)) (le_of_sq_le_sq hxy.ge (norm_nonneg _))
    obtain ⟨hL, hR⟩ := J.lift_action x
    change evenPart (A x) = B (oddPart x) at hL
    change oddPart (A x) = C (evenPart x) at hR
    have hsq : ‖B y‖^2 = ‖A x‖^2 := by rw [norm_split (A x), hL, hR, hz, hy]; simp
    exact (le_of_sq_le_sq hsq.le (norm_nonneg _)).trans ((A.le_opNorm x).trans_eq (congrArg _ hx))

end
end PersymmetricExtremals.Chains.Jacobi
