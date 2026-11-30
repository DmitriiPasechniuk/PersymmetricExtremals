import PersymmetricExtremals.Finite.Perron
import PersymmetricExtremals.Finite.Dirichlet

namespace PersymmetricExtremals.Finite

open Chains Matrix
open scoped BigOperators
noncomputable section

variable {n : ℕ} (J : Jacobi (n + 1))

/-- The quadratic form after conjugation by the diagonal ground-state matrix. -/
def groundForm (u psi : Fin (n + 1) → ℝ) : ℝ :=
  quadratic (1 - J.matrix) (fun i => u i * psi i)

theorem groundForm_variational (hJ : ∀ x ∈ spectrum ℝ J.matrix, x < 1)
    (u : Fin (n + 1) → ℝ) (hu : ∀ i, 0 < u i) (i : Fin (n + 1)) :
    IsGreatest {rho : ℝ | ∃ psi : Fin (n + 1) → ℝ, psi ≠ 0 ∧
      rho = (psi i)^2 / groundForm J u psi} (J.green i i / (u i)^2) := by
  have hA : (1 - J.matrix).PosDef := by
    have h := J.affine_posDef 1 (-1) (fun x hx => by linarith [hJ x hx])
    simpa [Matrix.scalar, sub_eq_add_neg] using h
  have hmax := inverse_diagonal_isGreatest (1 - J.matrix) hA i
  have hu2 : 0 < (u i)^2 := sq_pos_of_pos (hu i)
  have hnon (psi : Fin (n + 1) → ℝ) (hpsi : psi ≠ 0) :
      (fun j => u j * psi j) ≠ 0 := by
    intro h
    apply hpsi
    funext j
    have hj : u j * psi j = 0 := congrFun h j
    exact (mul_eq_zero.mp hj).resolve_left (hu j).ne'
  obtain ⟨v, hv, he⟩ := hmax.1
  let psi : Fin (n + 1) → ℝ := fun j => v j / u j
  have hpsi : psi ≠ 0 := by
    intro hz
    apply hv
    funext j
    have h : v j / u j = 0 := congrFun hz j
    exact (div_eq_zero_iff.mp h).resolve_right (hu j).ne'
  have huv : (fun j => u j * psi j) = v := by
    funext j
    exact mul_div_cancel₀ _ (hu j).ne'
  refine ⟨⟨psi, hpsi, ?_⟩, ?_⟩
  · rw [groundForm, huv, show J.green i i = _ from he]
    simp only [psi, div_pow]
    ring
  · rintro r ⟨w, hw, rfl⟩
    have h : (u i * w i)^2 / groundForm J u w ≤ J.green i i :=
      hmax.2 ⟨fun j => u j * w j, hnon w hw, rfl⟩
    apply (le_div_iff₀ hu2).mpr
    convert h using 1
    ring

end
end PersymmetricExtremals.Finite
