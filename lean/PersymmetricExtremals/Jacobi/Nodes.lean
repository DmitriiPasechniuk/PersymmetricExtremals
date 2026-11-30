import PersymmetricExtremals.Jacobi.OrthogonalRoots
import PersymmetricExtremals.Finite.Fiber
import Mathlib.Data.Finset.Sort

/-! The simple roots of the Jacobi polynomial are sorted by the
finite order isomorphism `Finset.orderEmbOfFin`. Their affine image is a `Nodes`
structure, so the finite realization and persymmetry results apply.
Source: the real orthogonal-polynomial zero theorem and `Finset.orderEmbOfFin`.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial Set
set_option backward.isDefEq.respectTransparency false

/-- The shifted Jacobi zeros in increasing order, as a finite order embedding.
-/
def shiftedRoots (a b : ℝ) (ha : -1<a) (hb : -1<b) (n : ℕ) : Fin n ↪o ℝ := by
  classical
  let p := shiftedPolynomial a b n
  have hp := shiftedPolynomial_roots ha hb n
  exact p.roots.toFinset.orderEmbOfFin ((Multiset.toFinset_card_of_nodup hp.2.1).trans hp.1)

/-- Every canonically ordered shifted Jacobi zero belongs to the root multiset and lies strictly between zero and one.
-/
theorem shiftedRoots_properties {a b : ℝ} (ha : -1<a) (hb : -1<b) {n : ℕ} (i : Fin n) :
    shiftedRoots a b ha hb n i∈(shiftedPolynomial a b n).roots ∧
      shiftedRoots a b ha hb n i∈Ioo (0:ℝ) 1 := by
  classical
  have hmem : shiftedRoots a b ha hb n i∈(shiftedPolynomial a b n).roots.toFinset :=
    Finset.orderEmbOfFin_mem _ _ i
  have hm : shiftedRoots a b ha hb n i∈(shiftedPolynomial a b n).roots := Multiset.mem_toFinset.mp hmem
  exact ⟨hm,(shiftedPolynomial_roots ha hb n).2.2.1 _ hm⟩

/-- The canonical shifted-zero list contains every real Jacobi zero and only those zeros.
-/
theorem shiftedRoots_exhaustive {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) (x : ℝ) :
    (shiftedPolynomial a b n).eval x=0 ↔ ∃ i:Fin n,shiftedRoots a b ha hb n i=x := by
  classical
  change (shiftedPolynomial a b n).IsRoot x ↔ ∃ i:Fin n,shiftedRoots a b ha hb n i=x
  rw [← mem_roots (shiftedPolynomial_ne_zero ha hb n),← Multiset.mem_toFinset]
  change x∈(shiftedPolynomial a b n).roots.toFinset ↔ x∈range (shiftedRoots a b ha hb n)
  rw [shiftedRoots,Finset.range_orderEmbOfFin]
  rfl

/-- The finite Jacobi nodes in decreasing order.
-/
def nodes (a b : ℝ) (ha : -1<a) (hb : -1<b) (n : ℕ) : PersymmetricExtremals.Finite.Nodes n where
  value i := 1-2*shiftedRoots a b ha hb n i
  strictAnti := by
    intro i j hij
    have h := (shiftedRoots a b ha hb n).strictMono hij
    linarith
theorem nodes_interval {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ} (i : Fin n) :
    (nodes a b ha hb n).value i ∈ Set.Ioo (-1) 1 := by
  obtain ⟨_, ht⟩ := shiftedRoots_properties ha hb i
  change -1 < 1 - 2 * shiftedRoots a b ha hb n i ∧ 1 - 2 * shiftedRoots a b ha hb n i < 1
  constructor <;> linarith [ht.1, ht.2]

end
end PersymmetricExtremals.Jacobi
