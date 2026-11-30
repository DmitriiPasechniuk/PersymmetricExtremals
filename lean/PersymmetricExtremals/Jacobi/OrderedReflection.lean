import PersymmetricExtremals.Jacobi.Reflection
import PersymmetricExtremals.Jacobi.Nodes
import Mathlib.Order.Hom.Set

/-! The complete shifted zero lists reflect in reverse order when the
Jacobi parameters are exchanged. This identifies the two spectral edges
of the Jacobi family.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Set

/-- The ordered shifted Jacobi zero list reflects in reverse order under parameter exchange.
-/
theorem shiftedRoots_reflection {a b : ℝ} (ha : -1<a) (hb : -1<b)
    {n : ℕ} (i : Fin n) :
    shiftedRoots a b ha hb n i=1-shiftedRoots b a hb ha n i.rev := by
  -- Completeness and strict ordering were proved for the roots, before comparing the two enumerations.
  let g : Fin n → ℝ := fun j => 1-shiftedRoots b a hb ha n j.rev
  have hg : StrictMono g := by
    intro j k hjk
    have hh := (shiftedRoots b a hb ha n).strictMono (Fin.rev_lt_rev.mpr hjk)
    dsimp [g]
    linarith
  have hr : Set.range (shiftedRoots a b ha hb n)=Set.range g := by
    ext t
    constructor
    · rintro ⟨j,rfl⟩
      have hz := (shiftedRoots_exhaustive ha hb n _).mpr ⟨j,rfl⟩
      have hrz := (reflected_zero_iff hb ha n).mpr hz
      obtain ⟨k,hk⟩ := (shiftedRoots_exhaustive hb ha n _).mp hrz
      refine ⟨k.rev,?_⟩
      dsimp [g]
      rw [Fin.rev_rev,hk]
      ring
    · rintro ⟨j,rfl⟩
      have hz := (shiftedRoots_exhaustive hb ha n _).mpr ⟨j.rev,rfl⟩
      have hrz := (reflected_zero_iff ha hb n).mpr hz
      exact (shiftedRoots_exhaustive ha hb n _).mp hrz
  exact congrFun ((shiftedRoots a b ha hb n).strictMono.eq_of_range_eq hg hr) i

/-- The Jacobi nodes satisfy the printed ordered parameter-reflection identity.
-/
theorem nodes_reflection {a b : ℝ} (ha : -1<a) (hb : -1<b)
    {n : ℕ} (i : Fin n) :
    (nodes a b ha hb n).value i.rev= -(nodes b a hb ha n).value i := by
  change 1-2*shiftedRoots a b ha hb n i.rev= -(1-2*shiftedRoots b a hb ha n i)
  rw [shiftedRoots_reflection ha hb i.rev,Fin.rev_rev]
  ring

end
end PersymmetricExtremals.Jacobi
