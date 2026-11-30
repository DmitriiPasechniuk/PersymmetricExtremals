import PersymmetricExtremals.Jacobi.AppendixNodeWeightFineLog
import PersymmetricExtremals.Finite.IndexHarmonicBounds

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem appendixFarIndex_injective (n : ℕ) :
    Function.Injective (appendixFarIndex : Fin (n+1) → ℕ) := by
  intro i j h
  apply Fin.ext
  change n+1-i.val=n+1-j.val at h
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem appendixFarIndex_real (i : Fin (n+1)) :
    (appendixFarIndex i:ℝ)=((n:ℝ)+1)-(i.val:ℝ) := by
  unfold appendixFarIndex
  rw [Nat.cast_sub i.isLt.le,Nat.cast_succ]

theorem appendixFarIndex_distance (i j : Fin (n+1)) :
    |(appendixFarIndex j:ℝ)-(appendixFarIndex i:ℝ)| = |(j.val:ℝ)-(i.val:ℝ)| := by
  rw [appendixFarIndex_real j,appendixFarIndex_real i]
  rw [show ((n:ℝ)+1-(j.val:ℝ))-((n:ℝ)+1-(i.val:ℝ))=(i.val:ℝ)-(j.val:ℝ) by ring,abs_sub_comm]

theorem appendixFarIndex_sum (i : Fin (n+1)) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.univ.erase i, f (appendixFarIndex j)) =
      ∑ r ∈ (Finset.Ico 1 (n+2)).erase (appendixFarIndex i), f r := by
  refine Finset.sum_bij (fun j _ => appendixFarIndex j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1
      (appendixFarIndex_injective n h),Finset.mem_Ico.mpr ⟨appendixFarIndex_pos j,?_⟩⟩
    unfold appendixFarIndex
    omega
  · intro a _ b _ h
    exact appendixFarIndex_injective n h
  · intro r hr
    have hr' := (Finset.mem_Ico.mp (Finset.mem_erase.mp hr).2)
    let j : Fin (n+1) := ⟨n+1-r,by omega⟩
    have hj : appendixFarIndex j=r := by
      change n+1-(n+1-r)=r
      omega
    refine ⟨j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,hj⟩
    intro h
    rw [h] at hj
    exact (Finset.mem_erase.mp hr).1 hj.symm

theorem appendix_weighted_gap_sum (i : Fin (n+1)) :
    (∑ j ∈ Finset.univ.erase i, 1/((appendixFarIndex j:ℝ)*|(j.val:ℝ)-(i.val:ℝ)|)) ≤
      3*indexHarmonic (appendixFarIndex i)/(appendixFarIndex i:ℝ) := by
  simp_rw [← appendixFarIndex_distance i]
  rw [appendixFarIndex_sum i (fun r : ℕ => 1/((r:ℝ)*|(r:ℝ)-(appendixFarIndex i:ℝ)|))]
  exact indexHarmonic_weighted_gap_sum (appendixFarIndex_pos i) (Nat.sub_le ..)

theorem appendix_gap_sum (i : Fin (n+1)) :
    (∑ j ∈ Finset.univ.erase i, |(j.val:ℝ)-(i.val:ℝ)|⁻¹) ≤ 2*indexHarmonic (n+1) := by
  simp_rw [← appendixFarIndex_distance i]
  rw [appendixFarIndex_sum i (fun r : ℕ => |(r:ℝ)-(appendixFarIndex i:ℝ)|⁻¹)]
  exact indexHarmonic_gap_sum (appendixFarIndex_pos i) (Nat.sub_le ..)

end
end PersymmetricExtremals
