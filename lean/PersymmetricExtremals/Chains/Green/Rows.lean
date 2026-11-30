import PersymmetricExtremals.Chains.Green.Bidiagonal
import PersymmetricExtremals.Chains.Green.Positivity

/-! Rows.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open PersymmetricExtremals.Operators Matrix
open scoped BigOperators Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- The identity `(∑ k : Fin N, (1-J.matrix) i k*f k) = (1-J.data.b i.val)*f i - (if h : 0 <
i.val then Real.sqrt (J.data.aSq i.val)*f ⟨i.val-1,by omega⟩ else 0) - (if h : i.val+1 < N then
Real.sqrt (J.data.aSq (i.val+1))*f ⟨i.val+1,h⟩ else 0)`.
-/
theorem pencil_row (i : Fin N) (f : Fin N → ℝ) :
    (∑ k : Fin N, (1-J.matrix) i k*f k) = (1-J.data.b i.val)*f i -
      (if h : 0 < i.val then Real.sqrt (J.data.aSq i.val)*f ⟨i.val-1,by omega⟩ else 0) -
      (if h : i.val+1 < N then Real.sqrt (J.data.aSq (i.val+1))*f ⟨i.val+1,h⟩ else 0) := by
  have ha (k : Fin N) : (1-J.matrix) i k =
      (if i = k then 1-J.data.b i.val else 0) +
      (if k.val+1 = i.val then -Real.sqrt (J.data.aSq i.val) else 0) +
      (if i.val+1 = k.val then -Real.sqrt (J.data.aSq k.val) else 0) := by
    simp only [Matrix.sub_apply, matrix, J.data.matrix_apply, Nat.zero_add, Matrix.one_apply]
    by_cases hik : i = k
    · subst k; simp
    · simp only [hik, ite_false, zero_sub]
      have hv : i.val ≠ k.val := fun he => hik (Fin.ext he)
      by_cases hu : i.val+1 = k.val
      · have hl : ¬k.val+1 = i.val := by omega
        simp [hu, hl]
      · by_cases hl : k.val+1 = i.val <;> simp [hu,hl]
  simp only [ha, add_mul, Finset.sum_add_distrib]
  have he := Bidiagonal.row_mul (fun k => 1-J.data.b k.val)
    (fun k => -Real.sqrt (J.data.aSq k.val)) i f
  simp only [Bidiagonal.matrix, add_mul, Finset.sum_add_distrib] at he
  rw [he]
  have hu : (∑ k : Fin N, (if i.val+1 = k.val then -Real.sqrt (J.data.aSq k.val) else 0)*f k) =
      if h : i.val+1 < N then -Real.sqrt (J.data.aSq (i.val+1))*f ⟨i.val+1,h⟩ else 0 := by
    by_cases hi : i.val+1 < N
    · let p : Fin N := ⟨i.val+1,hi⟩
      have he (k : Fin N) : i.val+1 = k.val ↔ k = p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      simp [hi, he, ite_mul, p]
    · have he (k : Fin N) : ¬i.val+1 = k.val := by omega
      simp [hi, he]
  rw [hu]
  split_ifs <;> ring

/-- The identity `(1-J.data.b i.val)*J.green i j - (if h : 0 < i.val then Real.sqrt (J.data.aSq
i.val)*J.green ⟨i.val-1,by omega⟩ j else 0) - (if h : i.val+1 < N then Real.sqrt (J.data.aSq
(i.val+1))*J.green ⟨i.val+1,h⟩ j else 0) = if i = j then 1 else 0`.
-/
theorem green_row (hm : (1-J.matrix).PosDef) (i j : Fin N) :
    (1-J.data.b i.val)*J.green i j -
      (if h : 0 < i.val then Real.sqrt (J.data.aSq i.val)*J.green ⟨i.val-1,by omega⟩ j else 0) -
      (if h : i.val+1 < N then Real.sqrt (J.data.aSq (i.val+1))*J.green ⟨i.val+1,h⟩ j else 0) =
      if i = j then 1 else 0 := by
  have he := congrArg (fun A => A i j)
    (Matrix.mul_nonsing_inv (1-J.matrix) (isUnit_iff_ne_zero.mpr hm.det_pos.ne'))
  rw [Matrix.mul_apply, J.pencil_row] at he
  exact he

end
end PersymmetricExtremals.Chains.Jacobi
