import PersymmetricExtremals.Finite.CosineVolterra

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

variable {n : ℕ} {γ d : ℝ}

theorem model_recurrenceLink_eq_entry (hγ : 0<γ) (hd : 0<d) (j : Fin n) :
    let J := model n γ d hγ hd
    recurrenceLink J (j.val+1)=J.matrix j.castSucc j.succ := by
  dsimp only
  rw [recurrenceLink_succ,model_upper hγ hd j]
  change sqrt (if 0<j.val+1 ∧ j.val+1≤n then
    B n γ d (j.val+1-1)*C n γ d (j.val+1)/4 else 0)=_
  rw [ite_eq_left ⟨Nat.succ_pos _,j.isLt⟩,Nat.add_sub_cancel,
    sqrt_div (mul_nonneg (B_pos hγ hd j.isLt).le (C_pos hγ hd (Nat.succ_pos _) j.isLt).le)]
  norm_num

theorem model_volterra_step (hγ : 0<γ) (hd : 0<d) (z : ℂ) {l : ℕ} (hl : l<n) :
    let J := model n γ d hγ hd
    let top : ℂ := topNode n γ d
    let p (j : ℕ) := complexModelValue n hγ hd j z
    let u (j : ℕ) := complexModelValue n hγ hd j top
    p (l+1)/u (l+1)-p l/u l = (z-top)*
      ((∑ j ∈ Finset.range (l+1), u j*p j)/((recurrenceLink J (l+1):ℂ)*u l*u (l+1))) := by
  dsimp only
  have hRight := model_volterra hγ hd z (l+1) (Nat.succ_le_of_lt hl)
  have hLeft := model_volterra hγ hd z l hl.le
  dsimp only at hRight hLeft
  rw [Finset.sum_range_succ] at hRight
  linear_combination hRight-hLeft

end
end PersymmetricExtremals.Finite.CosineModel
