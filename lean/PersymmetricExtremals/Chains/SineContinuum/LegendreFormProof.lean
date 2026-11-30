import PersymmetricExtremals.Chains.SineContinuum.LegendreFormBounds
import PersymmetricExtremals.Chains.SineContinuum.LegendreFormGreen
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace PersymmetricExtremals.Chains.SineContinuum.LegendreForm

open Real Set Filter
open scoped Topology
noncomputable section

theorem leftMode_deriv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    deriv leftMode s = leftFirst s :=
  (leftMode_hasDerivAt ⟨hs.1.le, hs.2⟩).deriv

theorem rightMode_deriv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    deriv rightMode s = rightFirst s :=
  (rightMode_hasDerivAt ⟨hs.1, hs.2.le⟩).deriv

theorem leftMode_iteratedDerivs {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    iteratedDeriv 1 leftMode s = leftFirst s ∧
      iteratedDeriv 2 leftMode s = leftSecond s ∧
      iteratedDeriv 3 leftMode s = leftThird s := by
  have h₁ : EqOn (deriv leftMode) leftFirst (Ioo (0 : ℝ) π) := fun _ hx =>
    leftMode_deriv hx
  have h₂ : EqOn (deriv (deriv leftMode)) leftSecond (Ioo (0 : ℝ) π) := fun x hx =>
    (h₁.deriv isOpen_Ioo hx).trans (leftFirst_hasDerivAt ⟨hx.1.le, hx.2⟩).deriv
  have h₃ : EqOn (deriv (deriv (deriv leftMode))) leftThird (Ioo (0 : ℝ) π) := fun x hx =>
    (h₂.deriv isOpen_Ioo hx).trans (leftSecond_hasDerivAt ⟨hx.1.le, hx.2⟩).deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 1),
    iteratedDeriv_one]
  exact ⟨h₁ hs, h₂ hs, h₃ hs⟩

theorem leftMode_flux {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (fun x => sin x * deriv leftMode x) ((1/4)*sin s*leftMode s) s := by
  refine (left_flux_hasDerivAt hs).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  rw [leftMode_deriv hx]

theorem leftMode_weighted_derivative {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    sin s * deriv leftMode s =
      2*angularParameter s*(1-angularParameter s)*deriv hypergeometricF (angularParameter s) := by
  have hp := angularParameter_mem ⟨hs.1.le, hs.2⟩
  have hn : ‖angularParameter s‖ < 1 := by simpa [Real.norm_of_nonneg hp.1] using hp.2
  rw [leftMode_deriv hs, (parameter_hasDerivAt hn).deriv, leftFirst]
  linear_combination 2 * parameterFirst (angularParameter s) * angularParameter_sin_sq s

theorem leftSecond_equation {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    leftSecond s = -cot s * leftFirst s + (1/4)*leftMode s := by
  have hs' := (sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
  have hFlux := ((hasDerivAt_sin s).mul (leftFirst_hasDerivAt ⟨hs.1.le, hs.2⟩)).deriv.symm.trans
    (left_flux_hasDerivAt hs).deriv
  rw [cot_eq_cos_div_sin]
  field_simp [hs']
  linear_combination 4 * hFlux

theorem leftThird_equation {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π) :
    leftThird s = (5/4 + cot s^2)*leftFirst s - cot s*leftSecond s := by
  have hs' := (sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
  have hc : HasDerivAt (fun x => -cos x / sin x) (1+cot s^2) s := by
    apply (((hasDerivAt_cos s).neg).div (hasDerivAt_sin s) hs').congr_deriv
    rw [cot_eq_cos_div_sin]
    simp only [Pi.neg_apply]
    field_simp [hs']
    ring
  have h := (hc.mul (leftFirst_hasDerivAt ⟨hs.1.le, hs.2⟩)).add
    ((leftMode_hasDerivAt ⟨hs.1.le, hs.2⟩).const_mul (1/4))
  have he : leftSecond =ᶠ[𝓝 s] fun x => (-cos x / sin x) * leftFirst x + (1/4)*leftMode x := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    rw [leftSecond_equation hx, cot_eq_cos_div_sin, neg_div]
  have hd := (leftSecond_hasDerivAt ⟨hs.1.le, hs.2⟩).deriv.symm.trans
    (h.congr_of_eventuallyEq he).deriv
  rw [cot_eq_cos_div_sin] at hd ⊢
  linear_combination hd

private theorem leftFirst_small {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (π/2)) :
    |leftFirst s| ≤ (2/π)*s := by
  have hsπ : s < π := lt_of_le_of_lt hs.2 (by linarith [pi_pos])
  have hs' : s ∈ Ico (0 : ℝ) π := ⟨hs.1.le, hsπ⟩
  have hsin := (sin_pos_of_pos_of_lt_pi hs.1 hsπ).le
  have hcos : (1:ℝ)/2 ≤ cos (s/2) := by
    have h := mul_le_sin (x := (π-s)/2) (by linarith) (by linarith [hs.1])
    rw [show (π-s)/2 = π/2-s/2 by ring, sin_pi_div_two_sub] at h
    have hl : (1:ℝ)/2 ≤ (2/π)*(π/2-s/2) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ pi_pos).mpr
      linarith [hs.2]
    exact hl.trans h
  have hp : (1:ℝ)/4 ≤ 1-angularParameter s := by
    rw [one_sub_angularParameter]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hcos 2]
  obtain ⟨ha, hab, _⟩ := parameter_derivative_bounds (angularParameter_mem hs')
  have hab' : parameterFirst (angularParameter s) ≤ 4/π := by
    calc
      _ ≤ (1/π)/(1-angularParameter s) := hab
      _ ≤ (1/π)/(1/4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hp
      _ = _ := by ring
  unfold leftFirst
  rw [abs_of_nonneg (mul_nonneg (div_nonneg hsin (by norm_num)) ha)]
  calc
    _ ≤ s/2*(4/π) := mul_le_mul (div_le_div_of_nonneg_right (sin_le hs.1.le) (by norm_num))
      hab' ha (div_nonneg hs.1.le (by norm_num))
    _ = _ := by ring

/-- The endpoint slopes vanish linearly on the two principal branches. -/
theorem kernel_endpoint_derivative_bounds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    ∃ C > 0,
      (∀ s ∈ Ioo 0 (min t (π/2)), |deriv (fun x => kernel x t) s| ≤ C*s) ∧
      (∀ s ∈ Ioo (max t (π/2)) π, |deriv (fun x => kernel x t) s| ≤ C*(π-s)) := by
  let A := (π/2)*rightMode t
  let B := (π/2)*leftMode t
  refine ⟨(|A|+|B|+1)*(2/π), by positivity, ?_, ?_⟩
  · intro s hs
    have hst := hs.2.trans_le (min_le_left t (π/2))
    have hsπ := hst.trans ht.2
    have he : (fun x => kernel x t) =ᶠ[𝓝 s] fun x => A*leftMode x := by
      filter_upwards [Iio_mem_nhds hst] with x hx
      have hx' : x < t := hx
      simp only [kernel, min_eq_left hx'.le, max_eq_right hx'.le, A]
      ring
    have h := ((leftMode_hasDerivAt ⟨hs.1.le, hsπ⟩).const_mul A).congr_of_eventuallyEq he
    have hb := leftFirst_small ⟨hs.1, (hs.2.trans_le (min_le_right _ _)).le⟩
    rw [h.deriv, abs_mul]
    calc
      _ ≤ |A| * ((2/π)*s) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (by positivity)) hs.1.le
  · intro s hs
    have hts := (le_max_left t (π/2)).trans_lt hs.1
    have hs₀ := ht.1.trans hts
    have he : (fun x => kernel x t) =ᶠ[𝓝 s] fun x => B*rightMode x := by
      filter_upwards [Ioi_mem_nhds hts] with x hx
      have hx' : t < x := hx
      simp [kernel, min_eq_right hx'.le, max_eq_left hx'.le, B]
    have h := ((rightMode_hasDerivAt ⟨hs₀, hs.2.le⟩).const_mul B).congr_of_eventuallyEq he
    have hb := leftFirst_small (s := π-s) ⟨sub_pos.mpr hs.2, by
      have hh := (le_max_right t (π/2)).trans_lt hs.1
      linarith⟩
    rw [h.deriv, abs_mul, rightFirst, abs_neg]
    calc
      _ ≤ |B| * ((2/π)*(π-s)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A]) (by positivity))
          (sub_nonneg.mpr hs.2.le)

end
end PersymmetricExtremals.Chains.SineContinuum.LegendreForm
