import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Basic parameters

The shifted size `N = n + (β + 1/2)/2` and the edge spectrum
`Λ_k = 2/(π²(k - 1/2)²)`, `k ≥ 1`, of Section 2.2.
-/

namespace PersymmetricExtremals

noncomputable section

/-- The shifted size `N = n + (β + 1/2)/2`. -/
def shiftedSize (β : ℝ) (n : ℕ) : ℝ := n + (β + 1 / 2) / 2

/-- The edge spectrum `Λ_k = 2/(π²(k - 1/2)²)`; the printed index is `k ≥ 1`. -/
def edgeEigenvalue (k : ℕ) : ℝ := 2 / (Real.pi ^ 2 * ((k : ℝ) - 1 / 2) ^ 2)

end

end PersymmetricExtremals
