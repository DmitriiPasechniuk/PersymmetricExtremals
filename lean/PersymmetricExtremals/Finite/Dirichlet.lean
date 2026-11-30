import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

namespace PersymmetricExtremals.Finite

open Matrix
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

/-- The inverse diagonal attains the point-evaluation Rayleigh quotient. -/
theorem inverse_diagonal_isGreatest (A : Matrix ι ι ℝ) (hA : A.PosDef) (i : ι) :
    IsGreatest {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ r = (x i)^2 / quadratic A x}
      (A⁻¹ i i) := by
  let e : ι → ℝ := Pi.single i 1
  let w := A⁻¹ *ᵥ e
  let g := A⁻¹ i i
  have he : e ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [e] at hi
  have hright : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hw : A *ᵥ w = e := by
    change A *ᵥ (A⁻¹ *ᵥ e) = e
    rw [mulVec_mulVec, hright, one_mulVec]
  have hwi : w i = g := by simp [w, g, e]
  have hd (x : ι → ℝ) : x ⬝ᵥ e = x i := by simp [e]
  have hq : quadratic A w = g := by rw [quadratic, hw, hd, hwi]
  have hne : w ≠ 0 := by
    intro hz
    rw [hz, Matrix.mulVec_zero] at hw
    exact he hw.symm
  have hg : 0 < g := by
    rw [← hq, quadratic]
    simpa using hA.dotProduct_mulVec_pos hne
  refine ⟨⟨w, hne, ?_⟩, ?_⟩
  · change g = (w i)^2 / quadratic A w
    rw [hwi, hq, sq, mul_div_cancel_right₀ _ hg.ne']
  · rintro r ⟨x, hx, rfl⟩
    have hxpos : 0 < quadratic A x := by simpa [quadratic] using hA.dotProduct_mulVec_pos hx
    let c := x i / g
    have hsym : w ⬝ᵥ (A *ᵥ x) = x i := by
      have ht : A.transpose = A := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
      conv_lhs => rw [← ht, dotProduct_transpose_mulVec, hw, hd]
    have hnon : 0 ≤ quadratic A (x - c • w) := by
      simpa [quadratic] using hA.posSemidef.dotProduct_mulVec_nonneg (x - c • w)
    have hdif : quadratic A (x - c • w) =
        quadratic A x - c * (x i) - c * (x i) + c^2 * g := by
      simp only [quadratic, mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, hw, hd, Pi.sub_apply, Pi.smul_apply, hwi]
      ring
    rw [hdif] at hnon
    apply (div_le_iff₀ hxpos).mpr
    have hcg : c * g = x i := div_mul_cancel₀ _ hg.ne'
    nlinarith [mul_nonneg hg.le hnon, congrArg (fun t : ℝ => t * c * g) hcg,
      congrArg (fun t : ℝ => t * x i) hcg]

end
end PersymmetricExtremals.Finite
