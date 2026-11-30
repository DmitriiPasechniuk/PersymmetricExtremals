import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

namespace PersymmetricExtremals

open Real

/-- The odd reciprocals in the Chebyshev edge sum, indexed starting at zero. -/
theorem odd_reciprocal_squares :
    HasSum (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1)^2) (π^2 / 8) := by
  let f (k : ℕ) := (1 : ℝ) / (k : ℝ)^2
  have hf : HasSum f (π^2 / 6) := hasSum_zeta_two
  have heq (k : ℕ) : f (2*k) = (1/4 : ℝ) * f k := by
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  have he : HasSum (fun k => f (2*k)) (π^2 / 24) := by
    convert hf.mul_left (1 / 4 : ℝ) using 1
    · funext k
      exact heq k
    · ring
  have hs : Summable (fun k => f (2*k+1)) :=
    hf.summable.comp_injective (by intro i j h; dsimp at h; omega)
  have h := he.even_add_odd hs.hasSum
  have hval : (∑' k : ℕ, f (2*k+1)) = π^2 / 8 := by
    linarith [h.unique hf]
  rw [← hval]
  simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hs.hasSum

end PersymmetricExtremals
