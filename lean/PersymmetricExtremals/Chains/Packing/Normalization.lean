import PersymmetricExtremals.Chains.Packing.Existence
import PersymmetricExtremals.Chains.Packing.IrreducibleTransport
import PersymmetricExtremals.Chains.Continuum.MatrixTraceBound

/-! Normalization.
-/
namespace PersymmetricExtremals.Chains.Packing
noncomputable section
open PersymmetricExtremals.Chains.Continuum MeasureTheory Real Set
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {J : PersymmetricExtremals.Chains.Jacobi N} {gap : ℝ}

namespace Representation
variable (P : Representation J.green gap)

/-- The interval blocks of a packing.
-/
def blocks (_hN : 0 < N) : Blocks (Fin N) where
  left := P.left
  right := P.right
  height i := J.green i i/N
  left_le_right i := by linarith [P.length i,one_div_pos.mpr (P.diagonal_pos i)]
  height_nonneg i := div_nonneg (P.diagonal_pos i).le (Nat.cast_nonneg _)
  disjoint := P.disjoint

/-- The packing density: the closed-cell step density of the blocks. -/
def density (hN : 0 < N) : ℝ → ℝ := (P.blocks hN).closedDensity

/-- The identity `(P.blocks hN).height i^2 * ((P.blocks hN).right i-(P.blocks hN).left i) =
Jacobi.atomicWeight J i`.
-/
theorem blocks_weight (hN : 0 < N) (i : Fin N) :
    (P.blocks hN).height i^2 * ((P.blocks hN).right i-(P.blocks hN).left i) = Jacobi.atomicWeight J i := by
  change (J.green i i/N)^2 * (P.right i-P.left i) = _
  rw [P.length]
  unfold Jacobi.atomicWeight
  field_simp [(P.diagonal_pos i).ne']

/-- The identity `(∫ x, sqrt (P.density hN x)) = 1`. -/
theorem density_root_mass (hN : 0 < N) : (∫ x, sqrt (P.density hN x)) = 1 := by
  rw [density,Blocks.closed_root_mass]
  change (∑ i : Fin N, J.green i i/N * (P.right i-P.left i)) = 1
  have he (i : Fin N) : J.green i i/N * (P.right i-P.left i) = 1/(N : ℝ) := by
    rw [P.length]
    field_simp [(P.diagonal_pos i).ne']
  simp_rw [he]
  simp [Nat.cast_ne_zero.mpr hN.ne']

/-- The identity `(∫ x, P.density hN x ^ (3/2 : ℝ)) = J.energy/(N : ℝ)^3`. -/
theorem density_energy (hN : 0 < N) :
    (∫ x, P.density hN x ^ (3/2 : ℝ)) = J.energy/(N : ℝ)^3 := by
  rw [density,Blocks.closed_energy]
  change (∑ i : Fin N, (J.green i i/N)^3 * (P.right i-P.left i)) = _
  have he (i : Fin N) : (J.green i i/N)^3 * (P.right i-P.left i) = J.green i i^2/(N : ℝ)^3 := by
    rw [P.length]
    field_simp [(P.diagonal_pos i).ne']
  simp_rw [he]
  exact (Finset.sum_div _ _ _).symm

end Representation
end
end PersymmetricExtremals.Chains.Packing
