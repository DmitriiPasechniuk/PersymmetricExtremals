import PersymmetricExtremals.Chains.Green.PackingGeometry
import Mathlib.Topology.Order.Real

/-! The packing intervals; the closed intervals have pairwise disjoint interiors.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open Real Matrix
open scoped Matrix Topology
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- The left endpoint of the packing interval of site `i`.
-/
def intervalLeft (hN : 0 < N) (i : Fin N) : ℝ :=
  if i.val = 0 then J.representationPoint hN i-1/J.green i i
  else if i.val+1 = N then J.representationPoint hN i
  else max (J.lift.position (by omega) ⟨2*i.val-1,by omega⟩)
    (J.representationPoint hN i-1/J.green i i)

/-- The right endpoint of the packing interval of site `i`; the interval has length `1/G_ii`. -/
def intervalRight (hN : 0 < N) (i : Fin N) : ℝ := J.intervalLeft hN i+1/J.green i i
/-- The closed packing interval of site `i`.
-/
def packingInterval (hN : 0 < N) (i : Fin N) := Set.Icc (J.intervalLeft hN i) (J.intervalRight hN i)

/-- The identity `J.intervalRight hN i-J.intervalLeft hN i = 1/J.green i i`. -/
theorem interval_length (hN : 0 < N) (i : Fin N) :
    J.intervalRight hN i-J.intervalLeft hN i = 1/J.green i i := by dsimp [intervalRight]; ring

/-- Membership: `J.representationPoint hN i ∈ J.packingInterval
hN i`.
-/
theorem representationPoint_mem_interval (hN : 0 < N) (h : PersymmetricExtremals.Operators.opNorm J.matrix < 1)
    (hir : J.Irreducible) (i : Fin N) : J.representationPoint hN i ∈ J.packingInterval hN i := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive h
  have hl : 0 < 1/J.green i i := one_div_pos.mpr hm.inv.diag_pos
  obtain ⟨hm',_⟩ := J.lift_pencils hp hm
  have hc := J.lift_centered hp hir
  have hx := (J.lift.position_strictMono (by omega) hm' hc.2 hc.1).monotone
  change J.intervalLeft hN i ≤ J.representationPoint hN i ∧
    J.representationPoint hN i ≤ J.intervalLeft hN i+1/J.green i i
  by_cases hi : i.val = 0
  · simp only [intervalLeft, hi, ite_true]; constructor <;> linarith
  · by_cases hin : i.val+1 = N
    · simp only [intervalLeft, hi, ite_false, hin, ite_true]; constructor <;> linarith
    · have he : J.lift.position (by omega) ⟨2*i.val-1,by omega⟩ ≤ J.representationPoint hN i := by
        apply hx
        change (⟨2*i.val-1,by omega⟩ : Fin (2*N)).val ≤
          (Centering.interleave N (Sum.inl i)).val
        simp only [Centering.interleave_left]; omega
      simp only [intervalLeft, hi, hin, ite_false]
      constructor
      · exact max_le he (by linarith)
      · have hh := le_max_right (J.lift.position (by omega) ⟨2*i.val-1,by omega⟩)
          (J.representationPoint hN i-1/J.green i i)
        linarith

/-- The bound `J.intervalRight hN i ≤ J.lift.position (by omega) ⟨2*i.val+1,by
omega⟩`.
-/
theorem intervalRight_le_even (hN : 0 < N) (h : PersymmetricExtremals.Operators.opNorm J.matrix < 1)
    (hir : J.Irreducible) (i : Fin N) (hin : i.val+1 < N) :
    J.intervalRight hN i ≤ J.lift.position (by omega) ⟨2*i.val+1,by omega⟩ := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive h
  obtain ⟨hm',_⟩ := J.lift_pencils hp hm
  have hc := J.lift_centered hp hir
  have hx := (J.lift.position_strictMono (by omega) hm' hc.2 hc.1).monotone
  have hy : J.representationPoint hN i ≤ J.lift.position (by omega) ⟨2*i.val+1,by omega⟩ := by
    apply hx
    change (Centering.interleave N (Sum.inl i)).val ≤ 2*i.val+1
    simp
  by_cases hi : i.val = 0
  · simpa [intervalRight, intervalLeft, hi] using hy
  · have hi0 : 0 < i.val := by omega
    have hn : ¬i.val+1 = N := by omega
    have hr := J.lift_interval_room hN h hir i hi0 hin
    simp only [intervalRight, intervalLeft, hi, hn, ite_false]
    rw [← max_add_add_right, max_le_iff]
    constructor <;> linarith

/-- The bound `J.lift.position (by omega) ⟨2*i.val-1,by omega⟩ ≤ J.intervalLeft
hN i`.
-/
theorem even_le_intervalLeft (hN : 0 < N) (h : PersymmetricExtremals.Operators.opNorm J.matrix < 1)
    (hir : J.Irreducible) (i : Fin N) (hi : 0 < i.val) :
    J.lift.position (by omega) ⟨2*i.val-1,by omega⟩ ≤ J.intervalLeft hN i := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive h
  obtain ⟨hm',_⟩ := J.lift_pencils hp hm
  have hc := J.lift_centered hp hir
  have hx := (J.lift.position_strictMono (by omega) hm' hc.2 hc.1).monotone
  simp only [intervalLeft, show i.val ≠ 0 by omega, ite_false]
  split_ifs
  · apply hx
    change 2*i.val-1 ≤ (Centering.interleave N (Sum.inl i)).val
    simp
  · exact le_max_left _ _

/-- The bound `J.intervalRight hN i ≤ J.intervalLeft hN j`. -/
theorem intervals_ordered (hN : 0 < N) (h : PersymmetricExtremals.Operators.opNorm J.matrix < 1)
    (hir : J.Irreducible) (i j : Fin N) (hij : i.val < j.val) :
    J.intervalRight hN i ≤ J.intervalLeft hN j := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive h
  obtain ⟨hm',_⟩ := J.lift_pencils hp hm
  have hc := J.lift_centered hp hir
  have hx := (J.lift.position_strictMono (by omega) hm' hc.2 hc.1).monotone
  apply (J.intervalRight_le_even hN h hir i (by omega)).trans
  apply le_trans ?_ (J.even_le_intervalLeft hN h hir j (by omega))
  apply hx
  change 2*i.val+1 ≤ 2*j.val-1
  omega

end
end PersymmetricExtremals.Chains.Jacobi
