import PersymmetricExtremals.Operators.Jacobi.InverseUniqueness
import PersymmetricExtremals.Operators.Spectral.Weights

/-! Discrete orthogonality of the monic leading polynomials for the first spectral measure.
-/
namespace PersymmetricExtremals.Operators.JacobiData
noncomputable section
open Polynomial
open scoped BigOperators Matrix
set_option backward.isDefEq.respectTransparency false
variable (J : JacobiData)

/-- Coordinate vector at a site; it is zero beyond the finite horizon. -/
def site (N s : ℕ) : Fin N → ℝ := fun i => if i.val = s then 1 else 0

/-- The product `∏_{t < s} √(a²_{t+1})` of the first `s` couplings. -/
def linkProduct (s : ℕ) : ℝ := ∏ t ∈ Finset.range s, Real.sqrt (J.aSq (t+1))

/-- The identity `J.linkProduct 0 = 1`. -/
@[simp] theorem linkProduct_zero : J.linkProduct 0 = 1 := by simp [linkProduct]
/-- The identity `J.linkProduct (s+1) = J.linkProduct s * Real.sqrt (J.aSq (s+1))`. -/
@[simp] theorem linkProduct_succ (s : ℕ) :
    J.linkProduct (s+1) = J.linkProduct s * Real.sqrt (J.aSq (s+1)) := Finset.prod_range_succ _ _

/-- The identity `site N s = Pi.single (⟨s,hs⟩ : Fin N) 1`. -/
theorem site_eq_single (N s : ℕ) (hs : s < N) :
    site N s = Pi.single (⟨s,hs⟩ : Fin N) 1 := by
  funext i
  simp [site, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- The identity `J.matrix 0 N *ᵥ site N 0 = J.b 0 • site N 0 + Real.sqrt (J.aSq 1) • site N 1`. -/
theorem matrix_site_zero (N : ℕ) (hN : 0 < N) :
    J.matrix 0 N *ᵥ site N 0 = J.b 0 • site N 0 + Real.sqrt (J.aSq 1) • site N 1 := by
  conv_lhs => rw [site_eq_single N 0 hN, Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply, J.matrix_apply]
  simp only [Nat.zero_add, Fin.ext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, site]
  split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add]
  all_goals first | contradiction | omega | congr 2

/-- The identity `J.matrix 0 N *ᵥ site N (s+1) = Real.sqrt (J.aSq (s+1)) • site N s + J.b (s+1) •
site N (s+1) + Real.sqrt (J.aSq (s+2)) • site N (s+2)`.
-/
theorem matrix_site_succ (N s : ℕ) (hs : s+1 < N) :
    J.matrix 0 N *ᵥ site N (s+1) = Real.sqrt (J.aSq (s+1)) • site N s +
      J.b (s+1) • site N (s+1) + Real.sqrt (J.aSq (s+2)) • site N (s+2) := by
  conv_lhs => rw [site_eq_single N (s+1) hs, Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply, J.matrix_apply]
  simp only [Nat.zero_add, Fin.ext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, site]
  split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add]
  all_goals first | omega | congr 2

/-- The leading continuants reproduce the coordinate basis under the Jacobi functional calculus.

The identity `aeval (J.matrix 0 N) (J.leading s) *ᵥ site N 0 = J.linkProduct s • site N s`.
-/
theorem leading_aeval_site (N s : ℕ) (hN : 0 < N) (hs : s < N)
    (hsq : ∀ t, 0 ≤ J.aSq t) :
    aeval (J.matrix 0 N) (J.leading s) *ᵥ site N 0 = J.linkProduct s • site N s := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [leading_one, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, J.matrix_site_zero N hN]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, linkProduct_succ,
      linkProduct_zero, one_mul]
    ring
  | more s h0 h1 =>
    rw [J.leading_add_two]
    simp only [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1 (by omega), h0 (by omega), Matrix.mulVec_smul, J.matrix_site_succ N s (by omega)]
    have hp : J.linkProduct (s+1)*Real.sqrt (J.aSq (s+1)) = J.linkProduct s*J.aSq (s+1) := by
      rw [linkProduct_succ, mul_assoc, ← pow_two, Real.sq_sqrt (hsq _)]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [linkProduct_succ (J := J) (s+1)]
    linear_combination hp*site N s i

end
end PersymmetricExtremals.Operators.JacobiData
