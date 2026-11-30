import PersymmetricExtremals.Chains.Packing.Normalization

/-! The gap 2 log N gives the printed matrix contribution 1/N.
-/
namespace PersymmetricExtremals.Chains.Packing
noncomputable section
open PersymmetricExtremals.Chains.Continuum Real
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {J : PersymmetricExtremals.Chains.Jacobi N} {gap : ℝ}

namespace Representation
variable (P : Representation J.green gap)

include P in
/-- The identity `sqrt (Jacobi.atomicWeight J i)*sqrt (Jacobi.atomicWeight J j) = sqrt (J.green i
i*J.green j j)/(N : ℝ)^2`.
-/
theorem sqrt_weight_product (_hN : 0 < N) (i j : Fin N) :
    sqrt (Jacobi.atomicWeight J i)*sqrt (Jacobi.atomicWeight J j) =
      sqrt (J.green i i*J.green j j)/(N : ℝ)^2 := by
  unfold Jacobi.atomicWeight
  rw [sqrt_div (P.diagonal_pos i).le,sqrt_div (P.diagonal_pos j).le,sqrt_sq (Nat.cast_nonneg N),sqrt_mul (P.diagonal_pos i).le]
  ring

/-- The bound `|J.normalizedGreen i j-atomicMatrix (Jacobi.atomicWeight J)
P.point i j| ≤ exp (-gap)*sqrt (Jacobi.atomicWeight J i)*sqrt (Jacobi.atomicWeight J j)`.
-/
theorem atomic_entry_error (hN : 0 < N) (i j : Fin N) :
    |J.normalizedGreen i j-atomicMatrix (Jacobi.atomicWeight J) P.point i j| ≤
      exp (-gap)*sqrt (Jacobi.atomicWeight J i)*sqrt (Jacobi.atomicWeight J j) := by
  have h := div_le_div_of_nonneg_right (P.error i j) (sq_nonneg (N : ℝ))
  change |((N : ℝ)^2)⁻¹*J.green i j -
    sqrt (Jacobi.atomicWeight J i)*sqrt (Jacobi.atomicWeight J j)*exp (-|P.point i-P.point j|)| ≤ _
  have hr : exp (-gap)*sqrt (Jacobi.atomicWeight J i)*sqrt (Jacobi.atomicWeight J j) =
      exp (-gap)*sqrt (J.green i i*J.green j j)/(N : ℝ)^2 := by
    rw [mul_assoc,P.sqrt_weight_product hN]
    ring
  rw [hr,P.sqrt_weight_product hN]
  calc
    _ = |J.green i j-sqrt (J.green i i*J.green j j)*exp (-|P.point i-P.point j|)|/(N : ℝ)^2 := by
      rw [show ((N : ℝ)^2)⁻¹*J.green i j - sqrt (J.green i i*J.green j j)/(N : ℝ)^2 *
          exp (-|P.point i-P.point j|) =
        (J.green i j-sqrt (J.green i i*J.green j j)*exp (-|P.point i-P.point j|))/(N : ℝ)^2 by ring]
      rw [abs_div,abs_of_nonneg (sq_nonneg (N : ℝ))]
    _ ≤ _ := h

end Representation
end
end PersymmetricExtremals.Chains.Packing
