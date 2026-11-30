import PersymmetricExtremals.Finite.SpectralPolynomial
import PersymmetricExtremals.Finite.Reconstruction

namespace PersymmetricExtremals.Finite
noncomputable section
open Real Matrix Polynomial PersymmetricExtremals.Operators PersymmetricExtremals.Chains
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- The recurrence polynomial with its positive coupling-product normalization.
-/
def normalizedLeading {n : ℕ} (J : Jacobi n) (m : ℕ) : ℝ[X] :=
  C (J.data.linkProduct m)⁻¹*J.data.leading m

/-- Every interior coupling product is strictly positive for an irreducible finite Jacobi chain.
-/
theorem linkProduct_pos {n : ℕ} {J : Jacobi n} (hJ:J.Irreducible) {m : ℕ} (hm:m<n) :
    0<J.data.linkProduct m := by
  unfold JacobiData.linkProduct
  apply Finset.prod_pos
  intro k hk
  have hk' := Finset.mem_range.mp hk
  exact Real.sqrt_pos.mpr (hJ (k+1) (by omega) (by omega))

/-- The normalized recurrence polynomial has at most its recurrence degree.
-/
theorem normalizedLeading_degree_le {n : ℕ} (J : Jacobi n) (m : ℕ) :
    (normalizedLeading J m).natDegree≤m := by
  unfold normalizedLeading
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  exact le_of_eq (J.data.block_natDegree J.coupling_nonneg 0 m)

/-- The normalized leading recurrence polynomial is the canonical orthogonal polynomial of the
same finite spectral measure.
-/
theorem normalizedLeading_eq_orthogonalPolynomial {n : ℕ} (M:DiscreteMeasure n) (i:Fin n) :
    normalizedLeading M.reconstructed i=M.orthogonalPolynomial i := by
  -- The spectral vector identity keeps its sign, not only the squared amplitudes.
  have hn : 0<n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hp := linkProduct_pos M.reconstructed_irreducible i.isLt
  apply M.evaluate_injective ((normalizedLeading_degree_le _ _).trans_lt i.isLt)
    (by rw [(M.orthogonalPolynomial_degree i).1]; exact i.isLt)
  rw [M.evaluate_orthogonalPolynomial]
  apply PiLp.ext
  intro k
  have h := spectral_leading_values M.reconstructed M.reconstructedBasis hn i.isLt k
  change (M.reconstructed.data.leading i).eval (M.node k)*M.eigenvectors ⟨0,hn⟩ k=
    M.reconstructed.data.linkProduct i*M.eigenvectors i k at h
  rw [M.eigenvectors_first hn] at h
  change Real.sqrt (M.weight k)*(normalizedLeading M.reconstructed i).eval (M.node k)=M.eigenvectors i k
  rw [normalizedLeading,Polynomial.eval_mul,Polynomial.eval_C]
  field_simp [hp.ne']
  linear_combination h

end
end PersymmetricExtremals.Finite
