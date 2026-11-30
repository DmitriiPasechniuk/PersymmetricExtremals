import PersymmetricExtremals.Chains.Green.Forward

/-! Markov.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open Matrix
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- The identity `J.green j i = J.green i j`. -/
theorem green_symmetric (hm : (1-J.matrix).PosDef) (i j : Fin N) :
    J.green j i = J.green i j := by simpa [green] using hm.inv.isHermitian.apply i j

/-- The identity `J.green i k*J.green j j = J.green i j*J.green j k`. -/
theorem green_markov (hm : (1-J.matrix).PosDef) (i j k : Fin N)
    (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val) :
    J.green i k*J.green j j = J.green i j*J.green j k := by
  have he : ∀ n, ∀ i : Fin N, i.val+n = j.val →
      J.green i k*J.green j j = J.green i j*J.green j k := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hi' : i = j := Fin.ext (by simpa using hi)
      subst i; ring
    | succ n ih =>
      intro i hi
      have hij' : i.val < j.val := by omega
      have hik : i.val < k.val := by omega
      let p : Fin N := ⟨i.val+1,by omega⟩
      have hh := ih p (by dsimp [p]; omega)
      rw [J.green_forward hm i k hik, J.green_forward hm i j hij']
      change (J.forwardRatio i*J.green p k)*J.green j j =
        (J.forwardRatio i*J.green p j)*J.green j k
      linear_combination J.forwardRatio i*hh
  exact he (j.val-i.val) i (by omega)

/-- The bound `0 < J.green i j`. -/
theorem green_entry_pos_of_le (hm : (1-J.matrix).PosDef) (hir : J.Irreducible)
    (i j : Fin N) (hij : i.val ≤ j.val) : 0 < J.green i j := by
  have he : ∀ n, ∀ i : Fin N, i.val+n = j.val → 0 < J.green i j := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hi' : i = j := Fin.ext (by simpa using hi)
      subst i; exact hm.inv.diag_pos
    | succ n ih =>
      intro i hi
      have hij : i.val < j.val := by omega
      rw [J.green_forward hm i j hij]
      apply mul_pos (J.forwardRatio_pos hm hir i (by omega))
      exact ih ⟨i.val+1,by omega⟩ (by change i.val+1+n = j.val; omega)
  exact he (j.val-i.val) i (by omega)

/-- The bound `0 < J.green i j`. -/
theorem green_entry_pos (hm : (1-J.matrix).PosDef) (hir : J.Irreducible) (i j : Fin N) :
    0 < J.green i j := by
  by_cases hij : i.val ≤ j.val
  · exact J.green_entry_pos_of_le hm hir i j hij
  · rw [J.green_symmetric hm j i]
    exact J.green_entry_pos_of_le hm hir j i (by omega)

end
end PersymmetricExtremals.Chains.Jacobi
