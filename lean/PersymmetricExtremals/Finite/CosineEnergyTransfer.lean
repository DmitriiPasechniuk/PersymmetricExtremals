import PersymmetricExtremals.Finite.CosineAffine

namespace PersymmetricExtremals.Finite.CosineModel

noncomputable section

/-- The sum-of-squares consequence of a diagonal comparison for the two
concrete networks in Appendix A. -/
theorem persymmetric_energy_transfer_of_diagonal {β : ℝ} (hβ : -1 < β) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin (n+1), ∃ e : ℝ, |e| ≤ r ∧
      (persymmetricJacobi β hβ n).val.green i i=(shiftedModel hβ n).green i i*(1+e)) :
    |(persymmetricJacobi β hβ n).val.energy-(shiftedModel hβ n).energy| ≤
      (r*(2+r))*(shiftedModel hβ n).energy := by
  let J := (persymmetricJacobi β hβ n).val
  let J₀ := shiftedModel hβ n
  have hpart (i : Fin (n+1)) :
      |(J.green i i)^2-(J₀.green i i)^2| ≤ (r*(2+r))*(J₀.green i i)^2 := by
    obtain ⟨e,he,hG⟩ := h i
    change J.green i i=J₀.green i i*(1+e) at hG
    rw [hG,show (J₀.green i i*(1+e))^2-(J₀.green i i)^2=
      (e*(2+e))*(J₀.green i i)^2 by ring,
      abs_mul (e*(2+e)) ((J₀.green i i)^2),abs_of_nonneg (sq_nonneg (J₀.green i i)),abs_mul]
    have he' : |2+e| ≤ 2+r := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add le_rfl he
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul he he' (abs_nonneg _) hr) (sq_nonneg _)
  change |J.energy-J₀.energy| ≤ (r*(2+r))*J₀.energy
  unfold Chains.Jacobi.energy
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hpart i))

end
end PersymmetricExtremals.Finite.CosineModel
