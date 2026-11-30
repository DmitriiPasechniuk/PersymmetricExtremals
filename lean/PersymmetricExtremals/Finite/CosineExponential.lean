import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

theorem exp_sub_exp_bound {A x y : ℝ} (hx : |x|≤A) (hy : |y|≤A) :
    |exp x-exp y|≤exp A*|x-y| := by
  have hD (u : ℝ) (_ : u∈Icc (-A) A) :
      HasDerivWithinAt exp (exp u) (Icc (-A) A) u := (hasDerivAt_exp u).hasDerivWithinAt
  have hB (u : ℝ) (hu : u∈Icc (-A) A) : ‖exp u‖≤exp A := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hu.2
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB (convex_Icc _ _)
      (abs_le.mp hy) (abs_le.mp hx))

theorem exp_linear_remainder {A x : ℝ} (hx : |x|≤A) :
    |exp x-1-x|≤exp A*x^2 := by
  let f (u : ℝ) := exp u-u
  let d (u : ℝ) := exp u-1
  have h₀ : 0≤A := (abs_nonneg _).trans hx
  have hSub : uIcc (0:ℝ) x⊆Icc (-A) A :=
    uIcc_subset_Icc ⟨neg_nonpos.mpr h₀,h₀⟩ (abs_le.mp hx)
  have hD (u : ℝ) (_ : u∈uIcc (0:ℝ) x) : HasDerivWithinAt f (d u) (uIcc (0:ℝ) x) u :=
    ((hasDerivAt_exp u).sub (hasDerivAt_id u)).hasDerivWithinAt
  have hB (u : ℝ) (hu : u∈uIcc (0:ℝ) x) : ‖d u‖≤exp A*|x| := by
    have H := exp_sub_exp_bound (y := 0) (abs_le.mpr (hSub hu)) (by simpa only [abs_zero] using h₀)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ exp A*|u| := by simpa only [d,exp_zero,sub_zero] using H
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hu)
        (exp_pos _).le
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_uIcc (0:ℝ) x) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,show f x-f 0=exp x-1-x by simp only [f,exp_zero,sub_zero]; ring] at H
  simpa only [mul_assoc,← pow_two,sq_abs] using H

theorem cosh_quadratic_remainder {A x : ℝ} (hx : |x|≤A) :
    |cosh x-1|≤exp A*x^2 := by
  have hp := exp_linear_remainder hx
  have hn := exp_linear_remainder (A := A) (x := -x) (by simpa only [abs_neg] using hx)
  rw [show cosh x-1=((exp x-1-x)+(exp (-x)-1-(-x)))/2 by rw [cosh_eq]; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (|exp x-1-x|+|exp (-x)-1-(-x)|)/2 :=
      div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (exp A*x^2+exp A*(-x)^2)/2 := div_le_div_of_nonneg_right (add_le_add hp hn) (by norm_num)
    _ = _ := by ring

end
end PersymmetricExtremals.Finite.CosineModel
