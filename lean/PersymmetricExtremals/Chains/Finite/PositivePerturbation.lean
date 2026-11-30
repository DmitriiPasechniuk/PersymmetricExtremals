import PersymmetricExtremals.Chains.Green.Contractivity
import PersymmetricExtremals.Operators.TwoTerm.Horizon

namespace PersymmetricExtremals.Chains.Jacobi

open Operators Matrix Real Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} (J : Jacobi N)

/-- Increase each of the off-diagonal couplings by `|t|` and keep the
  diagonal and the two unused coupling regions fixed. -/
def positivePerturbation (t : ℝ) : Jacobi N where
  data := ⟨J.data.b,fun i => if 0 < i ∧ i < N then (sqrt (J.data.aSq i)+|t|)^2 else J.data.aSq i⟩
  coupling_nonneg i := by
    change 0 ≤ (if 0 < i ∧ i < N then (sqrt (J.data.aSq i)+|t|)^2 else J.data.aSq i)
    by_cases hi : 0 < i ∧ i < N
    · rw [ite_eq_left hi]; exact sq_nonneg _
    · rw [ite_eq_right hi]; exact J.coupling_nonneg i
  coupling_zero := by simp only [Nat.lt_irrefl, false_and, ite_false, J.coupling_zero]
  diagonal_tail := J.diagonal_tail
  coupling_tail i hi := by simp only [not_lt_of_ge hi, and_false, ite_false, J.coupling_tail i hi]

theorem positivePerturbation_irreducible {t : ℝ} (ht : 0 < t) :
    (J.positivePerturbation t).Irreducible := by
  intro i hi hiN
  change 0 < if 0 < i ∧ i < N then (sqrt (J.data.aSq i)+|t|)^2 else J.data.aSq i
  rw [ite_eq_left ⟨hi,hiN⟩,abs_of_pos ht]
  exact sq_pos_of_pos (add_pos_of_nonneg_of_pos (sqrt_nonneg _) ht)

@[simp] theorem positivePerturbation_zero : J.positivePerturbation 0=J := by
  apply Jacobi.ext
  have h (i : ℕ) : (J.positivePerturbation 0).data.aSq i=J.data.aSq i := by
    change (if 0 < i ∧ i < N then (sqrt (J.data.aSq i)+|(0:ℝ)|)^2 else J.data.aSq i)=_
    simp only [abs_zero,add_zero,sq_sqrt (J.coupling_nonneg i),ite_self]
  exact Horizon.jacobiData_ext rfl (funext h)

/-- Entrywise continuity of the Jacobi matrix. -/
theorem positivePerturbation_matrix_continuous : Continuous (fun t : ℝ => (J.positivePerturbation t).matrix) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  have h (i : ℕ) : Continuous (fun t : ℝ => (J.positivePerturbation t).data.aSq i) := by
    by_cases hi : 0 < i ∧ i < N
    · simp only [positivePerturbation,ite_eq_left hi]
      fun_prop
    · simpa only [positivePerturbation,ite_eq_right hi] using (continuous_const (y := J.data.aSq i) : Continuous (fun _ : ℝ => _))
  simp only [Jacobi.matrix,JacobiData.matrix_apply,Nat.zero_add]
  split_ifs
  · exact continuous_const
  · exact continuous_sqrt.comp (h j.val)
  · exact continuous_sqrt.comp (h i.val)
  · exact continuous_const

/-- The Euclidean operator norm is continuous along the matrix perturbation. -/
theorem positivePerturbation_opNorm_continuous : Continuous (fun t : ℝ => opNorm (J.positivePerturbation t).matrix) :=
  continuous_norm.comp J.positivePerturbation_matrix_continuous

private theorem matrixDet_continuous : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ) := by
  classical
  change Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A.det)
  simp_rw [Matrix.det_apply]
  fun_prop

private theorem matrixAdjugate_continuous : Continuous (Matrix.adjugate : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine matrixDet_continuous.comp (continuous_pi fun a => continuous_pi fun b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply b).comp (continuous_apply a)

/-- At a contractive chain the inverse matrix, trace, and energy converge
  to those of the unperturbed chain. -/
theorem positivePerturbation_green_continuousAt (hc : opNorm J.matrix < 1) :
    ContinuousAt (fun t : ℝ => (J.positivePerturbation t).green) 0 := by
  let A (t : ℝ) := 1-(J.positivePerturbation t).matrix
  have hA : Continuous A := continuous_const.sub J.positivePerturbation_matrix_continuous
  have hd : (A 0).det≠0 := by
    unfold A
    rw [J.positivePerturbation_zero]
    exact (J.pencils_of_contractive hc).1.det_pos.ne'
  have hDet : Continuous (fun t => (A t).det) := matrixDet_continuous.comp hA
  have hAdj : Continuous (fun t => (A t).adjugate) := matrixAdjugate_continuous.comp hA
  simp only [Jacobi.green,Matrix.inv_def,Ring.inverse_eq_inv]
  change ContinuousAt (fun t => (A t).det⁻¹ • (A t).adjugate) 0
  exact (hDet.continuousAt.inv₀ hd).smul (hAdj.continuousAt (x := (0:ℝ)))

theorem positivePerturbation_trace_energy_continuousAt (hc : opNorm J.matrix < 1) :
    ContinuousAt (fun t : ℝ => (J.positivePerturbation t).green.trace) 0 ∧
    ContinuousAt (fun t : ℝ => (J.positivePerturbation t).energy) 0 := by
  have hg := J.positivePerturbation_green_continuousAt hc
  have hDiag (i : Fin N) : ContinuousAt (fun t : ℝ => (J.positivePerturbation t).green i i) 0 := by
    have hRow : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A i) := continuous_apply i
    have hEntry : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A i i) := (continuous_apply i).comp hRow
    exact hEntry.continuousAt.comp hg
  have hsum (f : Fin N → ℝ → ℝ) (hf : ∀ i, ContinuousAt (f i) 0) (s : Finset (Fin N)) :
      ContinuousAt (fun t => ∑ i ∈ s, f i t) 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih
  exact ⟨hsum _ hDiag Finset.univ,hsum _ (fun i => (hDiag i).pow 2) Finset.univ⟩

end
end PersymmetricExtremals.Chains.Jacobi
