import PersymmetricExtremals.Jacobi.AppendixChristoffelActualBounds
import PersymmetricExtremals.Jacobi.AppendixChristoffelRelative
import PersymmetricExtremals.Jacobi.AppendixChristoffelUpper

namespace PersymmetricExtremals

/-- The relative estimate on the exact pair of top Christoffel values at all sizes. -/
theorem appendix_christoffel_comparison {β : ℝ} (hβ : -1<β) :
    ∃ C>0, ∀ n m : ℕ, 0<m → m≤(n+1)/2+1 →
      |appendixChristoffelError hβ n m|≤C/(((n:ℝ)+1)*(m:ℝ)) :=
  appendix_christoffel_compare_from_upper hβ (appendix_canonical_christoffel_bounds hβ)
    (appendix_christoffel_upper_bounds hβ)

end PersymmetricExtremals
