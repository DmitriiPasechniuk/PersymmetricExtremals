import PersymmetricExtremals.Finite.WeightChart

/-! Every fibre element has the positively oriented polynomial eigenvectors
stated in the article. The basis is transported from the reconstruction.
Source: finite Lanczos--Stieltjes reconstruction from the first-site measure.
-/
namespace PersymmetricExtremals.Finite
noncomputable section
open PersymmetricExtremals.Operators PersymmetricExtremals.Chains Polynomial Matrix
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Reconstructed eigenvectors are square-root weights times the orthogonal polynomials.
-/
theorem DiscreteMeasure.eigenvectors_polynomial {N : ℕ} (M : DiscreteMeasure N) (i k : Fin N) :
    M.reconstructedBasis.Q i k = Real.sqrt (M.weight k) *
      (M.orthogonalPolynomial i).eval (M.node k) := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v k) (M.evaluate_orthogonalPolynomial i)
  exact h.symm

end
end PersymmetricExtremals.Finite
