import PersymmetricExtremals.Chains.Green.Markov

/-! The adjacent Green minor identity, derived from the inverse equations.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open Matrix Real
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- The Green flow `√(a²_{i+1}) G_{i,i+1}` across the edge leaving site `i`; zero at the last site.
-/
def edgeFlow (i : Fin N) : ℝ := if h : i.val+1 < N then
  sqrt (J.data.aSq (i.val+1))*J.green i ⟨i.val+1,h⟩ else 0

/-- The Green flow `√(a²_i) G_{i-1,i}` across the edge entering site `i`; zero at the first site.
-/
def incomingFlow (i : Fin N) : ℝ := if h : 0 < i.val then
  sqrt (J.data.aSq i.val)*J.green ⟨i.val-1,by omega⟩ i else 0

/-- The bound `0 < J.edgeFlow i`. -/
theorem edgeFlow_pos (hm : (1-J.matrix).PosDef) (hir : J.Irreducible)
    (i : Fin N) (hi : i.val+1 < N) : 0 < J.edgeFlow i := by
  rw [edgeFlow, dite_eq_left hi]
  exact mul_pos (sqrt_pos.mpr (hir _ (by omega) hi)) (J.green_entry_pos hm hir _ _)

/-- The balance d_i=1+t_{i-1}+t_i.

The identity `J.green i i = 1+J.incomingFlow i+J.edgeFlow i`.
-/
theorem centered_green_diagonal (hm : (1-J.matrix).PosDef)
    (hc : ∀ i < N, J.data.b i = 0) (i : Fin N) :
    J.green i i = 1+J.incomingFlow i+J.edgeFlow i := by
  have he := J.green_row hm i i
  simp only [hc i.val i.isLt, sub_zero, one_mul, ite_true] at he
  have hr : (if h : i.val+1 < N then
      sqrt (J.data.aSq (i.val+1))*J.green ⟨i.val+1,h⟩ i else 0) = J.edgeFlow i := by
    dsimp [edgeFlow]; split_ifs <;> first | rw [J.green_symmetric hm] | rfl
  rw [hr] at he
  change J.green i i-J.incomingFlow i-J.edgeFlow i = 1 at he
  linarith

/-- The adjacent Green minor identity, derived from the inverse equations.

The identity `sqrt (J.data.aSq j.val)*(J.green i i*J.green j j-J.green i j^2) = J.green i j`.
-/
theorem green_neighbor_minor (hm : (1-J.matrix).PosDef)
    (hc : ∀ i < N, J.data.b i = 0) (i j : Fin N) (hij : i.val+1 = j.val) :
    sqrt (J.data.aSq j.val)*(J.green i i*J.green j j-J.green i j^2) = J.green i j := by
  have hn : i.val+1 < N := by omega
  have hj : (⟨i.val+1,hn⟩ : Fin N) = j := Fin.ext hij
  have hne : i ≠ j := by intro he; have hh := congrArg Fin.val he; omega
  have hd := J.green_row hm i i
  have hs := J.green_row hm i j
  simp only [hc i.val i.isLt, sub_zero, one_mul, hn, dite_true,
    ite_true, hne, ite_false] at hd hs
  rw [hj, hij] at hd hs
  rw [J.green_symmetric hm i j] at hd
  by_cases hi : 0 < i.val
  · simp only [hi, dite_true] at hd hs
    let p : Fin N := ⟨i.val-1,by omega⟩
    have hm' := J.green_markov hm p i j (by dsimp [p]; omega) (by omega)
    linear_combination J.green i j*hd-J.green i i*hs-sqrt (J.data.aSq i.val)*hm'
  · simp only [hi, dite_false, sub_zero] at hd hs
    linear_combination J.green i j*hd-J.green i i*hs

/-- The identity `J.green i i*J.green j j/J.green i j^2 = 1+1/J.edgeFlow i`. -/
theorem green_neighbor_ratio (hm : (1-J.matrix).PosDef)
    (hc : ∀ i < N, J.data.b i = 0) (hir : J.Irreducible)
    (i j : Fin N) (hij : i.val+1 = j.val) :
    J.green i i*J.green j j/J.green i j^2 = 1+1/J.edgeFlow i := by
  have hp := J.green_entry_pos hm hir i j
  have hn : i.val+1 < N := by omega
  have hj : (⟨i.val+1,hn⟩ : Fin N) = j := Fin.ext hij
  have he := J.green_neighbor_minor hm hc i j hij
  have hcpl := sqrt_pos.mpr (hir j.val (by omega) j.isLt)
  rw [edgeFlow, dite_eq_left hn, hj, hij]
  field_simp [hp.ne', hcpl.ne']
  linear_combination he

end
end PersymmetricExtremals.Chains.Jacobi
