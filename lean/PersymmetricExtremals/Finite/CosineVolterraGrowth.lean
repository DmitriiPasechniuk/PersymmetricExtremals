import PersymmetricExtremals.Finite.CosineVolterra
import Mathlib.Analysis.SpecialFunctions.Exp

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

/-- Positive majorization of the normalized Volterra recurrence used in the small-angle regime. -/
theorem volterra_normalized_exponential_bound (q : ℕ → ℂ) (m : ℕ) {δ : ℝ} (hδ : 0≤δ)
    (hzero : ‖q 0‖≤1)
    (hstep : ∀ l<m, ∀ R : ℝ, (∀ j≤l, ‖q j‖≤R) →
      ‖q (l+1)-q l‖≤δ*((l:ℝ)+1)*R) :
    ∀ j≤m, ‖q j‖≤exp (δ*((j:ℝ)+1)^2) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact hzero.trans (Real.one_le_exp_iff.mpr (by positivity))
    | succ l =>
      let R := exp (δ*((l:ℝ)+1)^2)
      have hL : l<m := Nat.lt_of_succ_le hj
      have hRange (i : ℕ) (hi : i≤l) : ‖q i‖≤R := by
        have hI : i<l+1 := Nat.lt_succ_of_le hi
        refine (ih i hI ((Nat.le_of_lt hI).trans hj)).trans (exp_le_exp.mpr ?_)
        apply mul_le_mul_of_nonneg_left _ hδ
        have hIL : (i:ℝ)≤(l:ℝ) := by exact_mod_cast hi
        exact pow_le_pow_left₀ (by positivity) (add_le_add hIL le_rfl) 2
      have hh : ‖q (l+1)-q l‖≤δ*((l:ℝ)+1)*R := hstep l hL R hRange
      rw [show q (l+1)=(q (l+1)-q l)+q l by abel]
      calc
        _ ≤ ‖q (l+1)-q l‖+‖q l‖ := norm_add_le _ _
        _ ≤ δ*((l:ℝ)+1)*R+R := add_le_add hh (hRange l le_rfl)
        _ = (δ*((l:ℝ)+1)+1)*R := by ring
        _ ≤ exp (δ*((l:ℝ)+1))*R := mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
        _ = exp (δ*((l:ℝ)+1)+δ*((l:ℝ)+1)^2) := by rw [exp_add]
        _ ≤ _ := by
          rw [Nat.cast_succ]
          apply exp_le_exp.mpr
          have H : 0≤δ*((l:ℝ)+2) := by positivity
          nlinarith only [H]

end
end PersymmetricExtremals.Finite.CosineModel
