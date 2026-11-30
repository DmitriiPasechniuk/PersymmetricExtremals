import PersymmetricExtremals.Finite.Article

namespace PersymmetricExtremals

open Operators Polynomial
open scoped BigOperators

noncomputable section

/-- The ordered recurrence (1.6), with step `i + 1` at index `i`. -/
def chainTransfer {A : Type*} [Ring A] [Algebra ℝ A] (J : JacobiData) (X : ℕ → A) : ℕ → A
  | 0 => 1
  | 1 => X 0 - algebraMap ℝ A (J.b 0)
  | n + 2 => (X (n + 1) - algebraMap ℝ A (J.b (n + 1))) * chainTransfer J X (n + 1) -
      algebraMap ℝ A (J.aSq (n + 1)) * chainTransfer J X n

theorem chainTransfer_constant {A : Type*} [Ring A] [Algebra ℝ A]
    (J : JacobiData) (X : A) (n : ℕ) :
    chainTransfer J (fun _ => X) n = aeval X (J.leading n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chainTransfer]
  | one => simp [chainTransfer]
  | more n ih₀ ih₁ =>
    rw [chainTransfer, J.leading_add_two, map_sub, map_mul, map_sub, aeval_X,
      aeval_C, map_mul, aeval_C, ih₀, ih₁]

theorem closedFiber_chainTransfer_product {A : Type*} [Ring A] [Algebra ℝ A]
    {β : ℝ} (hβ : -1 < β) {n : ℕ} (J : closedFiber β hβ n) (X : A) :
    chainTransfer J.val.data (fun _ => X) n =
      (List.ofFn (fun i : Fin n => X - algebraMap ℝ A ((articleNodes β hβ n).value i))).prod := by
  rw [chainTransfer_constant]
  have h := J.property
  rw [Chains.Jacobi.matrix, ← JacobiData.block_eq_charpoly _ J.val.coupling_nonneg] at h
  change J.val.data.leading n = _ at h
  rw [h, Finite.Nodes.polynomial, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  change aeval X (Polynomial.X - Polynomial.C _) = _
  simp

/-- The response maximizers under the three normalizations of Section 1.4. -/
theorem response_maxima {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, (∑ i, (a i)^2) ≤ 1 ∧ r = ∑ i, d i * a i}
      (Real.sqrt (∑ i, (d i)^2)) ∧
    IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, (∀ i, |a i| ≤ 1) ∧ r = ∑ i, d i * a i}
      (∑ i, d i) ∧
    ∃ j : Fin n, (∀ i, d i ≤ d j) ∧
      IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, (∑ i, |a i|) ≤ 1 ∧ r = ∑ i, d i * a i}
        (d j) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let S := ∑ i, (d i)^2
  have hS : 0 < S :=
    (sq_pos_of_pos (hd i₀)).trans_le (Finset.single_le_sum
      (fun i (_ : i ∈ Finset.univ) => sq_nonneg (d i)) (Finset.mem_univ i₀))
  have hs := Real.sq_sqrt hS.le
  have hspos := Real.sqrt_pos.2 hS
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun i => d i / Real.sqrt S, ?_, ?_⟩
    · simp_rw [div_pow, hs, ← Finset.sum_div]
      exact (div_self hS.ne').le
    · simp_rw [← mul_div_assoc, ← Finset.sum_div, ← sq]
      change Real.sqrt S = S / Real.sqrt S
      exact (eq_div_iff hspos.ne').mpr (by nlinarith)
  · rintro r ⟨a, ha, rfl⟩
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d a
    have ht := mul_le_mul_of_nonneg_left ha hS.le
    change (∑ i, d i * a i)^2 ≤ S * ∑ i, (a i)^2 at hcs
    change (∑ i, d i * a i) ≤ Real.sqrt S
    have h : (∑ i, d i * a i)^2 ≤ S := hcs.trans (by simpa using ht)
    nlinarith
  · exact ⟨fun _ => 1, by simp, by simp⟩
  · rintro r ⟨a, ha, rfl⟩
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hd i).le
      ((le_abs_self _).trans (ha i))
  · obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ d ⟨i₀, Finset.mem_univ _⟩
    have hj' i := hj i (Finset.mem_univ i)
    refine ⟨j, hj', ⟨⟨Pi.single j 1, ?_, ?_⟩, ?_⟩⟩
    · simp only [Pi.single_apply, apply_ite abs, abs_one, abs_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, le_refl]
    · simp [Pi.single_apply, mul_ite]
    · rintro r ⟨a, ha, rfl⟩
      calc
        _ ≤ ∑ i, d j * |a i| := Finset.sum_le_sum fun i _ =>
          (mul_le_mul_of_nonneg_left (le_abs_self _) (hd i).le).trans
            (mul_le_mul_of_nonneg_right (hj' i) (abs_nonneg _))
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hd j).le ha

end
end PersymmetricExtremals
