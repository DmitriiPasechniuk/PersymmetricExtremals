import PersymmetricExtremals.Finite.GroundFlow
import PersymmetricExtremals.Finite.GroundStability

namespace PersymmetricExtremals.Finite

open Chains Operators Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The positive eigenvector at the top of the Jacobi spectrum, with first coordinate one. -/
def groundState (J : Jacobi (n + 1)) (hJ : J.Irreducible) : Fin (n + 1) → ℝ :=
  Classical.choose (positive_top_eigenvector J hJ)

theorem groundState_first (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    groundState J hJ 0 = 1 :=
  (Classical.choose_spec (positive_top_eigenvector J hJ)).1

theorem groundState_pos (J : Jacobi (n + 1)) (hJ : J.Irreducible) (k : Fin (n + 1)) :
    0 < groundState J hJ k :=
  (Classical.choose_spec (positive_top_eigenvector J hJ)).2.1 k

theorem groundState_mulVec (J : Jacobi (n + 1)) (hJ : J.Irreducible) :
    J.matrix *ᵥ groundState J hJ = topEigenvalue J • groundState J hJ :=
  (Classical.choose_spec (positive_top_eigenvector J hJ)).2.2

theorem groundState_edgeConductance_pos (J : Jacobi (n + 1)) (hJ : J.Irreducible) (k : Fin n) :
    0 < edgeConductance J (groundState J hJ) k := by
  have hk : 0 < J.matrix k.castSucc k.succ := by
    rw [Jacobi.matrix, JacobiData.matrix_apply,
      ite_eq_right (by intro h; have h' := congrArg Fin.val h; simp at h')]
    simpa only [Fin.val_castSucc, Fin.val_succ, ite_true, Nat.zero_add] using
      Real.sqrt_pos.mpr (hJ (k.val + 1) (by omega) (by omega))
  exact mul_pos (mul_pos hk (groundState_pos J hJ _)) (groundState_pos J hJ _)

theorem groundState_unique (J : Jacobi (n + 1)) (hJ : J.Irreducible)
    (v : Fin (n + 1) → ℝ) (hv : J.matrix *ᵥ v = topEigenvalue J • v) (h₀ : v 0 = 1) :
    v = groundState J hJ := by
  let u := groundState J hJ
  let z (k : Fin (n + 1)) := v k / u k
  have hzu : (fun k => u k * z k) = v := by
    funext k
    exact mul_div_cancel₀ _ (groundState_pos J hJ k).ne'
  have h0z : z 0 = 1 := by simp [z, u, h₀, groundState_first J hJ]
  have henergy := groundForm_eq_network J u z (groundState_mulVec J hJ)
  rw [groundForm, hzu, quadratic, sub_mulVec, one_mulVec, hv, dotProduct_sub, dotProduct_smul] at henergy
  have hpenalty : (∑ k, groundConductance J u k * z k ^ 2) =
      (1 - topEigenvalue J) * (v ⬝ᵥ v) := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (1 - topEigenvalue J) * (u k)^2 * (v k / u k)^2 =
      (1 - topEigenvalue J) * (v k * v k)
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 (groundState_pos J hJ k).ne'), pow_two]
  rw [networkQuadratic, hpenalty, smul_eq_mul] at henergy
  have hzero : (∑ k : Fin n, edgeConductance J u k * (z k.succ - z k.castSucc)^2) = 0 := by
    linarith only [henergy]
  have heq (k : Fin n) : z k.succ = z k.castSucc := by
    have hn (j : Fin n) : 0 ≤ edgeConductance J u j * (z j.succ - z j.castSucc)^2 :=
      mul_nonneg (groundState_edgeConductance_pos J hJ j).le (sq_nonneg _)
    have hz := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hn j) (Finset.mem_univ k)
    rw [hzero] at hz
    have h := (mul_eq_zero.mp (le_antisymm hz (hn k))).resolve_left
      (groundState_edgeConductance_pos J hJ k).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  have hz : ∀ j (hj : j < n + 1), z ⟨j, hj⟩ = 1 := by
    intro j
    induction j with
    | zero => intro _; exact h0z
    | succ j ih =>
      intro hj
      exact (heq ⟨j, by omega⟩).trans (ih (by omega))
  funext k
  have h := congrFun hzu k
  change u k * z k = v k at h
  rw [hz k.val k.isLt, mul_one] at h
  exact h.symm

end
end PersymmetricExtremals.Finite
