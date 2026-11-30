import PersymmetricExtremals.Finite.PlaneRotations
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The factors below are the coordinate-plane rotations in the
printed finite algorithm. Their products are orthogonal, preserve the
trace, and a nonconstant unfinished diagonal has entries on both sides
of its prescribed mean.
-/
namespace PersymmetricExtremals.Finite
noncomputable section
open Real Matrix Set
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A factor used by the printed algorithm, with its two axes and angle. -/
def IsCoordinateRotation (Q : Matrix ι ι ℝ) : Prop :=
  ∃ i j : ι,∃ θ : ℝ,i≠j ∧ θ∈Icc (0:ℝ) (Real.pi/2) ∧ Q=coordinateRotation i j θ

theorem coordinateRotation_trace (A : Matrix ι ι ℝ) (i j : ι) (hij : i≠j) (θ : ℝ) :
    Matrix.trace ((coordinateRotation i j θ)ᵀ*A*coordinateRotation i j θ)=Matrix.trace A := by
  rw [Matrix.trace_mul_cycle,coordinateRotation_mul_transpose i j hij θ,
    Matrix.one_mul]

/-- Every finite product of the factors is orthogonal. -/
theorem coordinateRotation_list_orthogonal (L : List (Matrix ι ι ℝ))
    (hL : ∀ Q∈L,IsCoordinateRotation Q) : L.prodᵀ*L.prod=1 := by
  induction L with
  | nil => simp
  | cons Q L ih =>
    obtain ⟨i,j,θ,hij,_,rfl⟩ := hL Q (by simp)
    have htail : ∀ Q∈L,IsCoordinateRotation Q := fun Q hQ => hL Q (by simp [hQ])
    rw [List.prod_cons,Matrix.transpose_mul]
    calc
      _ = L.prodᵀ*((coordinateRotation i j θ)ᵀ*coordinateRotation i j θ)*L.prod := by
        noncomm_ring
      _ = 1 := by rw [coordinateRotation_transpose_mul i j hij θ,Matrix.mul_one,ih htail]

theorem coordinateRotation_list_mul_transpose (L : List (Matrix ι ι ℝ))
    (hL : ∀ Q∈L,IsCoordinateRotation Q) : L.prod*L.prodᵀ=1 :=
  mul_eq_one_comm.mp (coordinateRotation_list_orthogonal L hL)

omit [DecidableEq ι] in
/-- The unfinished coordinates have zero total deviation from the mean. -/
theorem unfinished_diagonal_sum (A : Matrix ι ι ℝ) (S : Finset ι) (m : ℝ)
    (htrace : Matrix.trace A=(Fintype.card ι:ℝ)*m)
    (houtside : ∀ k,k∉S → A k k=m) :
    (∑ k∈S,(A k k-m))=0 := by
  calc
    _ = ∑ k : ι,(A k k-m) := Finset.sum_subset (Finset.subset_univ S) (by
      intro k _ hk
      rw [houtside k hk,sub_self])
    _ = Matrix.trace A-(Fintype.card ι:ℝ)*m := by
      rw [Finset.sum_sub_distrib]
      simp only [Matrix.trace,Matrix.diag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ = 0 := by rw [htrace,sub_self]

omit [DecidableEq ι] in
/-- If an unfinished coordinate is not the mean, a pair
straddles the mean. This supplies the two axes of the next printed rotation.
-/
theorem unfinished_diagonal_straddles (A : Matrix ι ι ℝ) (S : Finset ι) (m : ℝ)
    (htrace : Matrix.trace A=(Fintype.card ι:ℝ)*m)
    (houtside : ∀ k,k∉S → A k k=m)
    (hnot : ¬∀ k∈S,A k k=m) :
    ∃ i∈S,∃ j∈S,m<A i i ∧ A j j<m ∧ i≠j := by
  have hsum := unfinished_diagonal_sum A S m htrace houtside
  have habove : ∃ i∈S,m<A i i := by
    by_contra hn
    have hnonneg : ∀ i∈S,0≤m-A i i := by
      intro i hi
      have hh : ¬m<A i i := fun h => hn ⟨i,hi,h⟩
      linarith
    have hzero : (∑ i∈S,(m-A i i))=0 := by
      have he : (∑ i∈S,(m-A i i))= -(∑ i∈S,(A i i-m)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [he,hsum,neg_zero]
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    apply hnot
    intro i hi
    linarith [heach i hi]
  have hbelow : ∃ j∈S,A j j<m := by
    by_contra hn
    have hnonneg : ∀ j∈S,0≤A j j-m := by
      intro j hj
      have hh : ¬A j j<m := fun h => hn ⟨j,hj,h⟩
      linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    apply hnot
    intro j hj
    linarith [heach j hj]
  obtain ⟨i,hi,hiabove⟩ := habove
  obtain ⟨j,hj,hjbelow⟩ := hbelow
  refine ⟨i,hi,j,hj,hiabove,hjbelow,?_⟩
  intro hij
  subst j
  linarith

end
end PersymmetricExtremals.Finite
