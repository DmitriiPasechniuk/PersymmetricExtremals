import PersymmetricExtremals.Chains.Continuum.MeasureOperator

/-! Cauchy--Schwarz against the constant function, with the mass as transport constant.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Cauchy--Schwarz against the constant function, including zero mass.

The bound `(∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, f x^2 ∂μ`.
-/
theorem integral_sq_le_mass_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) : (∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, f x^2 ∂μ := by
  let a := hf.toLp f
  have hc : MemLp (fun _ : α => (1 : ℝ)) 2 μ := memLp_const 1
  let b := hc.toLp (fun _ => (1 : ℝ))
  have he : inner ℝ a b = ∫ x, f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hc.coeFn_toLp] with x hx hy
    change inner ℝ (a x) (b x) = f x
    rw [hx,hy]
    simp [RCLike.inner_apply]
  have ha : ‖a‖^2 = ∫ x, f x^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change inner ℝ (a x) (a x) = f x^2
    rw [hx]
    simp [pow_two]
  have hb : ‖b‖^2 = μ.real univ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have ht : (fun x => inner ℝ (b x) (b x)) =ᵐ[μ] (fun _ => (1 : ℝ)) := by
      filter_upwards [hc.coeFn_toLp] with x hx
      rw [hx]
      norm_num [RCLike.inner_apply]
    rw [integral_congr_ae ht, integral_const]
    simp
  have h := norm_inner_le_norm (𝕜 := ℝ) a b
  have hs := mul_self_le_mul_self (norm_nonneg _) h
  rw [← pow_two, ← pow_two, Real.norm_eq_abs, sq_abs, mul_pow, he, ha, hb] at hs
  simpa only [mul_comm] using hs

end
end PersymmetricExtremals.Chains.Continuum
