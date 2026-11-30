import PersymmetricExtremals.Finite.CosineLegendreCells

namespace PersymmetricExtremals.Finite.CosineModel

noncomputable section

theorem legendreEndpoint_indicator_sum {n : ℕ} (hn : 0 < n) (C : ℝ) :
    (∑ m : Fin (n+1), if m=0 ∨ m=Fin.last n then C else 0) = 2*C := by
  have hne : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro h
    exact hn.ne' (congrArg Fin.val h).symm
  have h (m : Fin (n+1)) :
      (if m=0 ∨ m=Fin.last n then C else 0) =
        (if m=0 then C else 0)+(if m=Fin.last n then C else 0) := by
    by_cases h₀ : m=0
    · simp [h₀,hne]
    · by_cases h₁ : m=Fin.last n
      · simp [h₁,hne.symm]
      · simp [h₀,h₁]
  simp_rw [h,Finset.sum_add_distrib]
  simp [two_mul]

end
end PersymmetricExtremals.Finite.CosineModel
