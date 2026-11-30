import PersymmetricExtremals.Finite.CosineEnvelopeAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

private theorem cosine_abs_sine_lower {x : ℝ} (hx : |x|≤7*π/8) :
    (2/(7*π))*|x|≤|sin x| := by
  have hAux (y : ℝ) (h₀ : 0≤y) (h₁ : y≤7*π/8) : (2/(7*π))*y≤sin y := by
    by_cases h : y≤π/2
    · have hK : 2/(7*π)≤2/π := div_le_div_of_nonneg_left (by norm_num) pi_pos
        (by linarith only [pi_pos])
      exact (mul_le_mul_of_nonneg_right hK h₀).trans (mul_le_sin h₀ h)
    · have hy₀ : 0≤π-y := by linarith only [h₁,pi_pos]
      have hy₁ : π-y≤π/2 := by linarith only [lt_of_not_ge h]
      calc
        _ = (2/π)*(y/7) := by ring
        _ ≤ (2/π)*(π-y) := mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)
        _ ≤ _ := by simpa only [sin_pi_sub] using mul_le_sin hy₀ hy₁
  by_cases h : 0≤x
  · rw [abs_of_nonneg h] at hx ⊢
    exact (hAux x h hx).trans (le_abs_self _)
  · have H := hAux (-x) (by linarith only [lt_of_not_ge h]) (by rwa [abs_of_neg (lt_of_not_ge h)] at hx)
    rw [sin_neg] at H
    rw [abs_of_neg (lt_of_not_ge h)]
    exact H.trans (neg_le_abs _)

private theorem cosine_complex_sine_norm_square (z : ℂ) :
    ‖Complex.sin z‖^2=sin z.re^2+sinh z.im^2 := by
  have h : Complex.sin z = ((sin z.re*cosh z.im:ℝ):ℂ)+((cos z.re*sinh z.im:ℝ):ℂ)*Complex.I := by
    rw [Complex.sin_eq]
    simp only [Complex.ofReal_mul,Complex.ofReal_sin,Complex.ofReal_cos,Complex.ofReal_sinh,Complex.ofReal_cosh]
  rw [Complex.sq_norm,h,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add,sub_zero]
  linear_combination (sin z.re)^2*(cosh_sq_sub_sinh_sq z.im)+(sinh z.im)^2*(sin_sq_add_cos_sq z.re)

/-- A dimension-independent lower bound for the complex sine on the large-angle strip. -/
theorem cosine_envelope_sine_lower : ∃ a > (0:ℝ), ∀ n≥7, ∀ θ∈cosineEnvelopeStrip n,
    a*‖θ‖≤‖Complex.sin θ‖ := by
  let a := min (2/(7*π)) (1:ℝ)
  have ha : 0<a := lt_min (by positivity) zero_lt_one
  refine ⟨a,ha,?_⟩
  intro n hn θ hθ
  have hN : (8:ℝ)≤(n:ℝ)+1 := by
    exact_mod_cast Nat.succ_le_succ hn
  have hq : 2/((n:ℝ)+1)≤π/8 := by
    calc
      _ ≤ 2/(8:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
      _ ≤ _ := by linarith only [two_le_pi]
  have hRe : |θ.re|≤7*π/8 := by linarith only [hθ.1,hq]
  have hR : a*|θ.re|≤|sin θ.re| :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (cosine_abs_sine_lower hRe)
  have hI : a*|θ.im|≤|sinh θ.im| := by
    rw [abs_sinh]
    calc
      _ ≤ 1*|θ.im| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ = |θ.im| := one_mul _
      _ ≤ _ := self_le_sinh_iff.mpr (abs_nonneg _)
  apply (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [cosine_complex_sine_norm_square,mul_pow,Complex.sq_norm,Complex.normSq_apply]
  calc
    _ = (a*|θ.re|)^2+(a*|θ.im|)^2 := by rw [mul_pow,mul_pow,sq_abs,sq_abs]; ring
    _ ≤ |sin θ.re|^2+|sinh θ.im|^2 := add_le_add
      (pow_le_pow_left₀ (by positivity) hR 2) (pow_le_pow_left₀ (by positivity) hI 2)
    _ = _ := by rw [sq_abs,sq_abs]

end
end PersymmetricExtremals.Finite.CosineModel
