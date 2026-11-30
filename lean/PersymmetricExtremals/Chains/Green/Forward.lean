import PersymmetricExtremals.Chains.Green.Rows
import PersymmetricExtremals.Operators.Jacobi.ContinuantIdentities

/-! Elimination of all rows preceding a site, directly from the inverse.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open PersymmetricExtremals.Operators Polynomial Matrix
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- The leading principal minor `det (1 - J_n)` of order `n`. -/
def prefixMinor (n : ℕ) := (J.data.leading n).eval 1
/-- The identity `J.prefixMinor 0 = 1`. -/
@[simp] theorem prefixMinor_zero : J.prefixMinor 0 = 1 := by simp [prefixMinor]
/-- The identity `J.prefixMinor 1 = 1-J.data.b 0`. -/
theorem prefixMinor_one : J.prefixMinor 1 = 1-J.data.b 0 := by simp [prefixMinor]
/-- The identity `J.prefixMinor (n+2) = (1-J.data.b (n+1))*J.prefixMinor (n+1)-J.data.aSq
(n+1)*J.prefixMinor n`.
-/
theorem prefixMinor_recurrence (n : ℕ) : J.prefixMinor (n+2) =
    (1-J.data.b (n+1))*J.prefixMinor (n+1)-J.data.aSq (n+1)*J.prefixMinor n := by simp only [prefixMinor, J.data.leading_add_two, eval_sub, eval_mul, eval_X, eval_C]

/-- The bound `0 < J.prefixMinor n`. -/
theorem prefixMinor_pos (hm : (1-J.matrix).PosDef) (n : ℕ) (hn : n ≤ N) :
    0 < J.prefixMinor n := by
  let e : Fin n → Fin N := fun i => ⟨i.val,by omega⟩
  have hi : Function.Injective e := by
    intro i j he; apply Fin.ext; simpa [e] using congrArg Fin.val he
  have hp := hm.submatrix hi
  have he : (1-J.matrix).submatrix e e = 1-J.data.matrix 0 n := by
    simp only [Matrix.submatrix_sub, Pi.sub_apply]
    rw [Matrix.submatrix_one e hi]
    change 1-(J.data.matrix 0 N).submatrix e e = _
    have hh : (J.data.matrix 0 N).submatrix e e = J.data.matrix 0 n := by
      simpa only [Nat.zero_add] using J.data.matrix_principal_block N 0 n (by omega)
    rw [hh]
  rw [he] at hp
  have he : J.prefixMinor n = (1-J.data.matrix 0 n).det := by
    rw [prefixMinor, JacobiData.leading, J.data.block_eq_charpoly J.coupling_nonneg,
      Matrix.eval_charpoly]
    congr 1
  rw [he]; exact hp.det_pos

/-- Elimination of all rows preceding a site, directly from the inverse.

The identity `J.prefixMinor (n+1)*J.green ⟨n,by omega⟩ j = Real.sqrt (J.data.aSq
(n+1))*J.prefixMinor n*J.green ⟨n+1,hn⟩ j`.
-/
theorem green_forward_identity (hm : (1-J.matrix).PosDef) (n : ℕ)
    (hn : n+1 < N) (j : Fin N) (hj : n < j.val) :
    J.prefixMinor (n+1)*J.green ⟨n,by omega⟩ j =
      Real.sqrt (J.data.aSq (n+1))*J.prefixMinor n*J.green ⟨n+1,hn⟩ j := by
  induction n with
  | zero =>
    have he := J.green_row hm ⟨0,by omega⟩ j
    have hij : (⟨0,by omega⟩ : Fin N) ≠ j := by
      intro he
      have hh := congrArg Fin.val he
      change 0 = j.val at hh
      omega
    simp [hij, hn] at he
    simpa [J.prefixMinor_one] using sub_eq_zero.mp he
  | succ n ih =>
    have hi := ih (by omega) (by omega)
    have he := J.green_row hm ⟨n+1,by omega⟩ j
    have hij : (⟨n+1,by omega⟩ : Fin N) ≠ j := by
      intro he
      have hh := congrArg Fin.val he
      change n+1 = j.val at hh
      omega
    simp only [Nat.succ_pos, Nat.add_sub_cancel, hn, dite_true,
      hij, ite_false] at he
    rw [J.prefixMinor_recurrence]
    have hs := Real.sq_sqrt (J.coupling_nonneg (n+1))
    linear_combination J.prefixMinor (n+1)*he + Real.sqrt (J.data.aSq (n+1))*hi +
      J.prefixMinor n*J.green ⟨n+1,by omega⟩ j*hs

/-- The forward ratio `√(a²_{i+1}) D_i / D_{i+1}` of consecutive prefix minors.
-/
def forwardRatio (i : Fin N) := Real.sqrt (J.data.aSq (i.val+1))*
  J.prefixMinor i.val/J.prefixMinor (i.val+1)

/-- The bound `0 < J.forwardRatio i`. -/
theorem forwardRatio_pos (hm : (1-J.matrix).PosDef) (hir : J.Irreducible)
    (i : Fin N) (hi : i.val+1 < N) : 0 < J.forwardRatio i :=
  div_pos (mul_pos (Real.sqrt_pos.mpr (hir _ (by omega) hi))
    (J.prefixMinor_pos hm i.val (by omega))) (J.prefixMinor_pos hm (i.val+1) (by omega))

/-- The identity `J.green i j = J.forwardRatio i*J.green ⟨i.val+1,by omega⟩ j`. -/
theorem green_forward (hm : (1-J.matrix).PosDef) (i j : Fin N) (hij : i.val < j.val) :
    J.green i j = J.forwardRatio i*J.green ⟨i.val+1,by omega⟩ j := by
  have he := J.green_forward_identity hm i.val (by omega) j hij
  dsimp [forwardRatio]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (J.prefixMinor_pos hm (i.val+1) (by omega)).ne').mpr
  convert he using 1; ring

end
end PersymmetricExtremals.Chains.Jacobi
