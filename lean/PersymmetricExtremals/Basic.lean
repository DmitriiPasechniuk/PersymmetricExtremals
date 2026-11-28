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

theorem edgeEigenvalue_pos {k : ℕ} (hk : 1 ≤ k) : 0 < edgeEigenvalue k := by
  unfold edgeEigenvalue
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < (k : ℝ) - 1 / 2 := by linarith
  positivity

end

end PersymmetricExtremals
