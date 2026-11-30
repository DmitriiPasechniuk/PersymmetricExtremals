import PersymmetricExtremals.Finite.CosineFactor
import PersymmetricExtremals.Finite.CosineShift

namespace PersymmetricExtremals.Finite.CosineModel

open Chains Matrix Polynomial
open scoped BigOperators

noncomputable section
variable {n : ℕ} {γ d : ℝ}

private theorem mul_transpose_entry (i j : Fin n) :
    (difference n γ d * (difference n γ d)ᵀ) i j =
      left n γ d i * difference n γ d j i.castSucc -
      right n γ d i * difference n γ d j i.succ :=
  difference_mul _ i j

/-- The short Gram matrix is the same scalar minus the shifted smaller chain. -/
theorem mul_transpose (hγ : 0 < γ) (hd : 0 < d) :
    difference (n+1) γ d * (difference (n+1) γ d)ᵀ =
      Matrix.scalar (Fin (n+1)) (topNode (n+1) γ d) -
        (model n (γ+1) d (by positivity) hd).matrix := by
  have hγ' : 0 < γ+1 := by positivity
  apply tridiagonal_ext
  · show (difference (n+1) γ d * (difference (n+1) γ d)ᵀ)ᵀ = _
    simp
  · show (Matrix.scalar (Fin (n+1)) (topNode (n+1) γ d) -
      (model n (γ+1) d hγ' hd).matrix)ᵀ = _
    rw [Matrix.transpose_sub, (model n (γ+1) d hγ' hd).matrix_isHermitian.isSymm.eq]
    simp [Matrix.scalar_apply]
  · intro i
    rw [mul_transpose_entry, difference_left, difference_right, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq, model_diagonal hγ' hd]
    change left (n+1) γ d i * left (n+1) γ d i -
      right (n+1) γ d i * (-right (n+1) γ d i) = _
    rw [mul_neg, sub_neg_eq_add, left_sq hγ hd i.isLt, right_sq hγ hd i.isLt]
    linarith only [shifted_diagonal hγ hd (show i.val ≤ n by omega)]
  · intro i
    have h0 : i.castSucc ≠ i.succ := by intro h; have hp := congrArg Fin.val h; simp at hp
    have h1 : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    rw [mul_transpose_entry, difference_zero _ _ (by simp) (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), mul_zero, zero_sub,
      ← h1, difference_left, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ h0, zero_sub, model_upper hγ' hd]
    change -(right (n+1) γ d i * left (n+1) γ d (i+1)) =
      -(Real.sqrt (B n (γ+1) d i * C n (γ+1) d (i+1)) / 2)
    have hC := (C_pos (n := n+1) hγ hd (m := i.val+1) (by omega) (by omega)).le
    have hB := (B_pos (n := n+1) hγ hd (m := i.val+1) (by omega)).le
    rw [right, left, ← Real.sqrt_mul (show 0 ≤ C (n+1) γ d (i+1) / 2 by positivity),
      show C (n+1) γ d (i+1) / 2 * (B (n+1) γ d (i+1) / 2) =
        (C (n+1) γ d (i+1) * B (n+1) γ d (i+1)) / 4 by ring,
      Real.sqrt_div (mul_nonneg hC hB), shifted_offdiagonal hγ hd i.isLt]
    norm_num
  · intro i j h
    have hne : i ≠ j := by intro he; subst j; omega
    have h₁ : i.val+1 ≠ j.val := by omega
    have h₂ : j.val+1 ≠ i.val := by omega
    rw [mul_transpose_entry, difference_zero _ _ (by intro hij; exact hne (Fin.ext hij.symm)) (by simpa using h₂),
      difference_zero _ _ (by simpa using Ne.symm h₁) (by simp only [Fin.val_succ]; omega),
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne, Jacobi.matrix,
      Operators.JacobiData.matrix_apply]
    simp [hne, h₁, h₂]

/-- Natural-to-printed node indexing: node `k` here is printed `k+1`. -/
def node (n : ℕ) (γ d : ℝ) (k : Fin (n+1)) : ℝ :=
  Real.cos ((k+γ) * step n γ d)

theorem node_strictAnti (hγ : 0 < γ) (hd : 0 < d) : StrictAnti (node n γ d) := by
  intro i j hij
  have hi : (0:ℝ) ≤ i.val := by positivity
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
  have hij' : (i.val:ℝ) < j.val := by exact_mod_cast hij
  have hh := step_pos (n := n) hγ hd
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) hh.le)
  · rw [← size_mul_step (n := n) hγ hd]
    exact mul_le_mul_of_nonneg_right (by unfold size; linarith) hh.le
  · exact mul_lt_mul_of_pos_right (by linarith) hh

theorem node_zero : node n γ d 0 = topNode n γ d := by
  simp [node, topNode]

private theorem mem_spectrum_complement {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (a z : ℝ) :
    a-z ∈ spectrum ℝ (Matrix.scalar (Fin k) a - A) ↔ z ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  change ¬ IsUnit (Matrix.scalar (Fin k) (a-z) - (Matrix.scalar (Fin k) a - A)) ↔
    ¬ IsUnit (Matrix.scalar (Fin k) z - A)
  rw [map_sub, show Matrix.scalar (Fin k) a - Matrix.scalar (Fin k) z -
    (Matrix.scalar (Fin k) a - A) = -(Matrix.scalar (Fin k) z - A) by abel, IsUnit.neg_iff]

private theorem gram_spectrum (D : Matrix (Fin n) (Fin (n+1)) ℝ) (z : ℝ) :
    z ∈ spectrum ℝ (Dᵀ * D) ↔ z = 0 ∨ z ∈ spectrum ℝ (D * Dᵀ) := by
  have h := Matrix.charpoly_mul_comm_of_le Dᵀ D (by simp)
  simp only [Fintype.card_fin, Nat.add_sub_cancel_left, pow_one] at h
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, h, Polynomial.IsRoot,
    Polynomial.eval_mul, Polynomial.eval_X, mul_eq_zero]

/-- The model Jacobi coefficients give the printed cosine nodes. -/
theorem model_spectrum (n : ℕ) (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d) :
    spectrum ℝ (model n γ d hγ hd).matrix = Set.range (node n γ d) := by
  induction n generalizing γ d with
  | zero =>
    have hmat : (model 0 γ d hγ hd).matrix = Matrix.scalar (Fin 1) (topNode 0 γ d) := by
      ext i j
      fin_cases i
      fin_cases j
      rw [model_diagonal hγ hd, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      simp [B_last hγ hd]
    rw [hmat, show Matrix.scalar (Fin 1) (topNode 0 γ d) =
      algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (topNode 0 γ d) by rfl, spectrum.scalar_eq]
    ext z
    simp [Set.mem_singleton_iff, Set.mem_range, Fin.fin_one_eq_zero, node_zero, eq_comm]
  | succ n ih =>
    have hγ' : 0 < γ+1 := by positivity
    ext z
    rw [← mem_spectrum_complement _ (topNode (n+1) γ d) z, ← transpose_mul hγ hd,
      gram_spectrum, mul_transpose hγ hd]
    have hmem : topNode (n+1) γ d - z ∈ spectrum ℝ
        (Matrix.scalar (Fin (n+1)) (topNode (n+1) γ d) -
          (model n (γ+1) d hγ' hd).matrix) ↔
        z ∈ Set.range (node n (γ+1) d) := by
      rw [mem_spectrum_complement, ih (γ+1) d hγ' hd]
    have hnode (k : Fin (n+1)) : node n (γ+1) d k = node (n+1) γ d k.succ := by
      unfold node
      rw [step_shift]
      simp only [Fin.val_succ]
      push_cast
      congr 1
      ring
    rw [hmem, sub_eq_zero]
    constructor
    · intro hz
      rcases hz with hz | ⟨k, rfl⟩
      · exact ⟨0, node_zero.trans hz⟩
      · exact ⟨k.succ, (hnode k).symm⟩
    · rintro ⟨k, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) k
      · exact Or.inl node_zero.symm
      · exact Or.inr ⟨j, hnode j⟩

theorem model_topEigenvalue (hγ : 0 < γ) (hd : 0 < d) :
    topEigenvalue (model n γ d hγ hd) = topNode n γ d := by
  apply (topEigenvalue_max _).unique
  rw [model_spectrum]
  refine ⟨⟨0, node_zero⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [← node_zero]
  exact (node_strictAnti hγ hd).antitone (Fin.zero_le k)

end
end PersymmetricExtremals.Finite.CosineModel
