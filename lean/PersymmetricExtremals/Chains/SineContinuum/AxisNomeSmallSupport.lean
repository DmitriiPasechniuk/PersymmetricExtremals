import PersymmetricExtremals.Chains.SineContinuum.AxisNomeCutoff
import PersymmetricExtremals.Chains.SineContinuum.NomeGeometricBounds

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

theorem axisEll_square_comparison {ell : ℝ} (h : axisEllCutoff ≤ ell) :
    2*ell ≤ ell^2-π^2 := by
  have hn : 0 ≤ ell-axisEllCutoff := sub_nonneg.mpr h
  have hs : 0 ≤ ell+axisEllCutoff-2 := by linarith [axisEllCutoff_lower]
  nlinarith [mul_nonneg hn hs, axisEllCutoff_root]

theorem axisNome_mem {u : ℝ} (hu : 0 < u) : axisNome u ∈ Ioo (0:ℝ) 1 := by
  unfold axisNome
  exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos (axisEll_pos hu))⟩

theorem axisR_nonneg_of_ell {u : ℝ} (hu : 0 < u) (hb : axisEllCutoff ≤ axisEll u) :
    0 ≤ deriv axisR u := by
  have hq := axisNome_mem hu
  have hderiv := (axisAOne_nome_derivative hu).1
  have hapos := (axisA_pos hu).1
  have hEuler := nomeTau_euler_nonneg hq
  have hTau := nomeTau_pos_of_mem hq
  have h₁ : 1 ≤ deriv axisAOne u := by
    rw [hderiv]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hEuler) hTau.le)
  have h₂ := axisEll_square_comparison hb
  have hp : 0 ≤ axisEll u^2 - π^2 := le_trans (mul_nonneg (by norm_num) (axisEll_pos hu).le) h₂
  have hprod : 2*axisEll u ≤ deriv axisAOne u * (axisEll u^2-π^2) := by
    calc
      _ ≤ axisEll u^2 - π^2 := h₂
      _ = 1 * (axisEll u^2-π^2) := by rw [one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hp
  have hR := (axis_q_first_derivatives hu).2
  have hscale : 0 < 2*π^2 := by positivity
  apply le_of_mul_le_mul_left _ hscale
  rw [mul_zero, hR]
  exact mul_nonneg hapos.le (sub_nonneg.mpr hprod)

theorem axisR_nonneg_to_uB {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    0 ≤ deriv axisR u := by
  have h := (axis_small_cutoff_iff hu).1 hb
  rw [axisNome, exp_le_exp, neg_le_neg_iff] at h
  exact axisR_nonneg_of_ell hu h

end
end PersymmetricExtremals.Chains.SineContinuum
