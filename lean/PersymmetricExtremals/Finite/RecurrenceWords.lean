import PersymmetricExtremals.Finite.Recurrence
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace PersymmetricExtremals

open Operators
noncomputable section

/-- The ordered words and their coefficients in the noncommuting continuant. -/
def recurrenceWords (J : JacobiData) : ℕ → List (ℝ × List ℕ)
  | 0 => [(1, [])]
  | 1 => [(1, [0]), (-J.b 0, [])]
  | n + 2 =>
      ((recurrenceWords J (n + 1)).map fun w => (w.1, (n + 1) :: w.2)) ++
      ((recurrenceWords J (n + 1)).map fun w => ((-J.b (n + 1))*w.1, w.2)) ++
      ((recurrenceWords J n).map fun w => ((-J.aSq (n + 1))*w.1, w.2))

theorem recurrenceWords_support (J : JacobiData) (n : ℕ) (w : ℝ × List ℕ)
    (hw : w ∈ recurrenceWords J n) : w.2.Pairwise (· > ·) ∧ ∀ i ∈ w.2, i < n := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero =>
    simp [recurrenceWords] at hw
    subst w
    simp
  | one =>
    simp only [recurrenceWords, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp
  | more n ih₀ ih₁ =>
    simp only [recurrenceWords, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · obtain ⟨hp, hs⟩ := ih₁ v hv
      refine ⟨List.pairwise_cons.mpr ⟨hs, hp⟩, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact (hs i hi).trans (by omega)
    · exact ⟨(ih₁ v hv).1, fun i hi => ((ih₁ v hv).2 i hi).trans (by omega)⟩
    · exact ⟨(ih₀ v hv).1, fun i hi => ((ih₀ v hv).2 i hi).trans (by omega)⟩

def evaluateRecurrenceWords {A : Type*} [Ring A] [Algebra ℝ A]
    (X : ℕ → A) (W : List (ℝ × List ℕ)) : A :=
  (W.map (fun w => algebraMap ℝ A w.1 * (w.2.map X).prod)).sum

private theorem evaluateRecurrenceWords_cons {A : Type*} [Ring A] [Algebra ℝ A]
    (X : ℕ → A) (W : List (ℝ × List ℕ)) (j : ℕ) :
    evaluateRecurrenceWords X (W.map (fun w => (w.1, j :: w.2))) =
      X j * evaluateRecurrenceWords X W := by
  induction W with
  | nil => simp [evaluateRecurrenceWords]
  | cons w ws ih =>
    simp only [List.map_cons, evaluateRecurrenceWords, List.sum_cons, List.prod_cons]
    have he : algebraMap ℝ A w.1 * X j = X j * algebraMap ℝ A w.1 :=
      Algebra.commutes w.1 (X j)
    rw [← mul_assoc, he, mul_assoc]
    change X j * _ + evaluateRecurrenceWords X (ws.map (fun w => (w.1, j :: w.2))) = _
    rw [ih, mul_add]
    rfl

private theorem evaluateRecurrenceWords_scale {A : Type*} [Ring A] [Algebra ℝ A]
    (X : ℕ → A) (W : List (ℝ × List ℕ)) (a : ℝ) :
    evaluateRecurrenceWords X (W.map (fun w => (a * w.1, w.2))) =
      algebraMap ℝ A a * evaluateRecurrenceWords X W := by
  induction W with
  | nil => simp [evaluateRecurrenceWords]
  | cons w ws ih =>
    simp only [List.map_cons, evaluateRecurrenceWords, List.sum_cons, map_mul, mul_assoc]
    change algebraMap ℝ A a * _ + evaluateRecurrenceWords X (ws.map (fun w => (a*w.1, w.2))) = _
    rw [ih, mul_add]
    rfl

theorem evaluateRecurrenceWords_eq_transfer {A : Type*} [Ring A] [Algebra ℝ A]
    (J : JacobiData) (X : ℕ → A) (n : ℕ) :
    evaluateRecurrenceWords X (recurrenceWords J n) = chainTransfer J X n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [evaluateRecurrenceWords, recurrenceWords, chainTransfer]
  | one => simp [evaluateRecurrenceWords, recurrenceWords, chainTransfer, sub_eq_add_neg]
  | more n ih₀ ih₁ =>
    have happ (W Z : List (ℝ × List ℕ)) :
        evaluateRecurrenceWords X (W ++ Z) = evaluateRecurrenceWords X W + evaluateRecurrenceWords X Z := by
      simp [evaluateRecurrenceWords]
    rw [recurrenceWords, happ, happ, evaluateRecurrenceWords_cons,
      evaluateRecurrenceWords_scale, evaluateRecurrenceWords_scale, ih₀, ih₁, chainTransfer]
    simp only [map_neg, neg_mul, sub_eq_add_neg, add_mul]

open Matrix Polynomial in
theorem scalarTransfer_single_update {n : ℕ} (J : Chains.Jacobi n) (i : Fin n) (δ : ℝ)
    (hd : IsUnit (1 - J.matrix).det) :
    let e : Fin n → ℝ := Pi.single i 1
    let R := replicateCol Unit (δ • e) * replicateRow Unit e
    chainTransfer J.data (fun k : ℕ => 1 + if k = i.val then δ else 0) n =
      (1 - J.matrix + R).det ∧
    (1 - J.matrix + R).det = (1 - J.matrix).det * (1 + δ * J.green i i) := by
  let e : Fin n → ℝ := Pi.single i 1
  let K : JacobiData := { J.data with b := fun k => J.data.b k - if k = i.val then δ else 0 }
  constructor
  · have h (m : ℕ) : chainTransfer J.data (fun k : ℕ => 1 + if k = i.val then δ else 0) m =
        chainTransfer K (fun _ => (1 : ℝ)) m := by
      induction m using Nat.twoStepInduction with
      | zero => rfl
      | one =>
        simp only [chainTransfer, Algebra.algebraMap_self, RingHom.id_apply, K]
        ring
      | more m ih₀ ih₁ =>
        simp only [chainTransfer, Algebra.algebraMap_self, RingHom.id_apply, ih₀, ih₁, K]
        ring
    rw [h, chainTransfer_constant, aeval_def, Algebra.algebraMap_self, eval₂_id,
      JacobiData.leading, K.block_eq_charpoly J.coupling_nonneg, eval_charpoly]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases hai : a = i
      · subst a
        simp [JacobiData.matrix_apply, Chains.Jacobi.matrix, K, Matrix.mul_apply]
        ring
      · have ha : a.val ≠ i.val := fun h => hai (Fin.ext h)
        simp [JacobiData.matrix_apply, Chains.Jacobi.matrix, K, Matrix.mul_apply, hai, ha]
    · have hz : e a * e b = 0 := by
        by_cases h : a = i
        · subst a
          simp [e, Ne.symm hab]
        · simp [e, Pi.single_apply, h]
      simp [JacobiData.matrix_apply, Chains.Jacobi.matrix, K, hab, Matrix.mul_apply]
      exact Or.inr (mul_eq_zero.mp hz)
  · change (_ + replicateCol Unit (δ • e) * replicateRow Unit e).det = _
    rw [det_add_replicateCol_mul_replicateRow hd]
    congr 1
    rw [det_unique]
    simp [Chains.Jacobi.green, Matrix.mul_apply, e, Pi.single_apply, mul_ite]

end
end PersymmetricExtremals
