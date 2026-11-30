import PersymmetricExtremals.Finite.SemiIterative
import PersymmetricExtremals.Finite.Reversal
import Mathlib.Analysis.SpecificLimits.Basic

namespace PersymmetricExtremals

open Filter Matrix
open scoped Topology

noncomputable section

/-- The sites in Figure 1, in dimension `n + 1`. -/
def semiIterativeSite {n : ℕ} (i : Fin (n + 1)) : ℝ :=
  ((i.val : ℝ) + 1/2) / ((n : ℝ) + 1)

private theorem inv_size_tendsto_zero :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)

theorem semiIterative_limit (i : (n : ℕ) → Fin (n + 1))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hi : Tendsto (fun n => semiIterativeSite (i n)) atTop (𝓝 t)) :
    Tendsto (fun n => (semiIterative (n + 1)).val.green (i n) (i n) / ((n : ℝ) + 1))
      atTop (𝓝 (2 * (1 - t))) ∧
    Tendsto (fun n => (Finite.reverse (semiIterative (n + 1)).val).green (i n) (i n) /
      ((n : ℝ) + 1)) atTop (𝓝 (2 * t)) := by
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have he (n : ℕ) : (1 / 2 : ℝ) / ((n : ℝ) + 1) = (1 / 2) * ((n : ℝ) + 1)⁻¹ :=
      div_eq_mul_inv _ _
    simp_rw [he]
    simpa only [mul_zero] using inv_size_tendsto_zero.const_mul (1 / 2 : ℝ)
  have hfirst : ∀ᶠ n in atTop, (i n).val ≠ 0 := by
    filter_upwards [hi.eventually (Ioi_mem_nhds (show t / 2 < t by linarith [ht.1])),
      hhalf.eventually (Iio_mem_nhds (show 0 < t / 2 by linarith [ht.1]))] with n ha hb
    intro hz
    have he : semiIterativeSite (i n) = (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
      simp [semiIterativeSite, hz]
    exact (not_lt_of_ge ha.le) (he ▸ hb)
  have hlast : ∀ᶠ n in atTop, (i n).rev.val ≠ 0 := by
    have hh : Tendsto (fun n : ℕ => 1 - (1/2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hhalf
    filter_upwards [hi.eventually (Iio_mem_nhds (show t < (1 + t) / 2 by linarith [ht.2])),
      hh.eventually (Ioi_mem_nhds (show (1 + t) / 2 < 1 by linarith [ht.2]))] with n ha hb
    intro hz
    have hn : (i n).val = n := by
      have hn := (i n).isLt
      rw [Fin.val_rev] at hz
      omega
    have he : semiIterativeSite (i n) = 1 - (1/2 : ℝ) / ((n : ℝ) + 1) := by
      rw [semiIterativeSite, hn]
      have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hd.ne']
      ring
    exact (not_lt_of_ge ha.le) (he.symm ▸ hb)
  have he₁ : Tendsto (fun n => 2 * (1 - semiIterativeSite (i n)) + (((n : ℝ) + 1)⁻¹)) atTop
      (𝓝 (2 * (1 - t))) := by
    simpa only [add_zero] using ((tendsto_const_nhds.sub hi).const_mul 2).add inv_size_tendsto_zero
  have he₂ : Tendsto (fun n => 2 * semiIterativeSite (i n) + (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (2 * t)) :=
    add_zero (2 * t) ▸ (hi.const_mul 2).add inv_size_tendsto_zero
  refine ⟨he₁.congr' ?_, he₂.congr' ?_⟩
  · filter_upwards [hfirst] with n hn
    rw [semiIterative_green_diagonal, ite_eq_right hn, semiIterativeSite]
    have hd : 0 < (n : ℝ) + 1 := by positivity
    field_simp [hd.ne']
    ring
  · filter_upwards [hlast] with n hn
    rw [Finite.reverse_green, Matrix.submatrix_apply, semiIterative_green_diagonal,
      ite_eq_right hn, semiIterativeSite, Fin.val_rev, Nat.cast_sub (by have := (i n).isLt; omega)]
    push_cast
    have hd : 0 < (n : ℝ) + 1 := by positivity
    field_simp [hd.ne']
    ring

theorem semiIterative_energy_limit :
    Tendsto (fun n : ℕ => (semiIterative (n + 1)).val.energy / ((n : ℝ) + 1)^3)
      atTop (𝓝 (4/3)) := by
  have h : Tendsto (fun n : ℕ => (4/3 : ℝ) - (((n : ℝ) + 1)⁻¹) +
      (2/3) * ((((n : ℝ) + 1)⁻¹)^2)) atTop (𝓝 (4/3)) := by
    simpa using (tendsto_const_nhds.sub inv_size_tendsto_zero).add
      ((inv_size_tendsto_zero.pow 2).const_mul (2/3))
  apply h.congr
  intro n
  rw [semiIterative_energy]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  field_simp [hn.ne']
  ring

end
end PersymmetricExtremals
