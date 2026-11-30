import PersymmetricExtremals.Chains.Green.Bidiagonal
import Mathlib.Logic.Equiv.Fin.Basic

/-! Odd/even grouping, with zero-based even indices representing odd sites.
-/
namespace PersymmetricExtremals.Chains.Centering
variable (N : ℕ)

/-- Odd/even grouping, with zero-based even indices representing odd sites. -/
def groupPairs : Fin N ⊕ Fin N ≃ Fin N × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv i := by cases i <;> simp
  right_inv p := by rcases p with ⟨i,j⟩; fin_cases j <;> simp

/-- The interleaving `inl i ↦ 2i`, `inr i ↦ 2i+1` of two copies of `Fin N` into `Fin (2N)`.
-/
def interleave : Fin N ⊕ Fin N ≃ Fin (2*N) :=
  (groupPairs N).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm N 2)))

/-- The identity `(interleave N (Sum.inl i)).val = 2*i.val`. -/
@[simp] theorem interleave_left (i : Fin N) :
    (interleave N (Sum.inl i)).val = 2*i.val := by simp [interleave,groupPairs]

/-- The identity `(interleave N (Sum.inr i)).val = 2*i.val+1`. -/
@[simp] theorem interleave_right (i : Fin N) :
    (interleave N (Sum.inr i)).val = 2*i.val+1 := by simp [interleave,groupPairs,Nat.add_comm]

end PersymmetricExtremals.Chains.Centering
