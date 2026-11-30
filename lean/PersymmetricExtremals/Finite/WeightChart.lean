import PersymmetricExtremals.Finite.OrderedBasis

/-! Every positive probability vector reconstructs a matrix in the fibre;
every fibre matrix is recovered from its first-site spectral probabilities.
The two inverse identities prove an equivalence.
Source: de Boor and Golub, finite inverse spectral reconstruction.
-/

namespace PersymmetricExtremals.Finite
noncomputable section
open PersymmetricExtremals.Operators PersymmetricExtremals.Chains
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- The positive spectral probability vectors of open weight simplex.
-/
abbrev WeightSimplex (N : ℕ) := {w : Fin N → ℝ // (∀ i, 0 < w i) ∧ ∑ i, w i = 1}

/-- Combine the prescribed support nodes with arbitrary positive probability weights.
-/
def Nodes.measure {N : ℕ} (S : Nodes N) (w : WeightSimplex N) : DiscreteMeasure N where
  node := S.value
  distinct := S.strictAnti.injective
  weight := w.val
  positive := w.property.1
  probability := w.property.2

/-- Every positive spectral probability vector gives a matrix in the fixed fibre.
-/
def reconstructFiber {N : ℕ} (S : Nodes N) (w : WeightSimplex N) : Fiber N S.polynomial :=
  ⟨(S.measure w).reconstructed, (S.measure w).reconstructed_irreducible,
    (S.measure w).reconstructed_charpoly⟩

/-- Extract the positive first-site weights in the prescribed node order.
-/
def spectralWeights {n : ℕ} (S : Nodes (n+1)) (J : Fiber (n+1) S.polynomial) :
    WeightSimplex (n+1) := by
  let B := orderedBasis S J.val J.property
  have hi : Function.Injective B.eigenvalues := by
    rw [show B.eigenvalues = S.value from orderedBasis_values S J.val J.property]
    exact S.strictAnti.injective
  refine ⟨B.weight 0, ?_, B.weight_sum 0⟩
  intro k
  exact (J.val.data.spectral_endpoint_positive B J.val.coupling_nonneg J.property.1 hi k).1

/-- Reconstruction recovers the fibre matrix from its extracted spectral weights.
-/
theorem reconstruct_spectralWeights {n : ℕ} (S : Nodes (n+1))
    (J : Fiber (n+1) S.polynomial) : reconstructFiber S (spectralWeights S J) = J := by
  -- The given and reconstructed matrices have the same ordered nodes and first-site probabilities.
  apply Subtype.ext
  let B := orderedBasis S J.val J.property
  let M := S.measure (spectralWeights S J)
  have he : B.eigenvalues = M.reconstructedBasis.eigenvalues := orderedBasis_values S J.val J.property
  have hi : Function.Injective B.eigenvalues := by
    rw [he]
    exact S.strictAnti.injective
  apply (unique_of_spectral_weights J.val M.reconstructed J.property.1 B M.reconstructedBasis he hi ?_).symm
  intro k
  exact (M.reconstructed_weight (Nat.succ_pos n) k).symm

/-- Extracting weights after reconstruction recovers the input probability vector.
-/
theorem spectralWeights_reconstruct {n : ℕ} (S : Nodes (n+1)) (w : WeightSimplex (n+1)) :
    spectralWeights S (reconstructFiber S w) = w := by
  -- Compare the chosen basis with the explicit reconstruction basis at the same simple spectral nodes.
  apply Subtype.ext
  funext k
  let J := reconstructFiber S w
  let B := orderedBasis S J.val J.property
  let M := S.measure w
  have he : B.eigenvalues = M.reconstructedBasis.eigenvalues := orderedBasis_values S J.val J.property
  have hi : Function.Injective B.eigenvalues := by
    rw [he]
    exact S.strictAnti.injective
  have h := basis_weights_independent J.val B M.reconstructedBasis he hi k
  exact h.trans (M.reconstructed_weight (by omega) k)

/-- The irreducible arbitrary-polynomial fibre is equivalent to the open weight simplex.
-/
def weightEquiv {n : ℕ} (S : Nodes (n+1)) : Fiber (n+1) S.polynomial ≃ WeightSimplex (n+1) where
  toFun := spectralWeights S
  invFun := reconstructFiber S
  left_inv := reconstruct_spectralWeights S
  right_inv := spectralWeights_reconstruct S

end
end PersymmetricExtremals.Finite
