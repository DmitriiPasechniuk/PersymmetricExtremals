import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

theorem sine_lower_two_thirds {x : ℝ} (hx : 0≤x) (hupper : x≤2*π/3) :
    x/π≤sin x := by
  by_cases h : x≤π/2
  · calc
      _ ≤ 2*(x/π) := by linarith only [div_nonneg hx pi_pos.le]
      _ = 2/π*x := by ring
      _ ≤ _ := mul_le_sin hx h
  · have h' : π-x≤π/2 := by linarith only [not_le.mp h]
    have h'' : 0≤π-x := by linarith only [hupper,pi_pos]
    have H := mul_le_sin h'' h'
    rw [sin_pi_sub] at H
    calc
      _ ≤ (2*(π-x))/π := div_le_div_of_nonneg_right (by linarith only [hupper]) pi_pos.le
      _ = 2/π*(π-x) := by ring
      _ ≤ _ := H

theorem log_sine_hasDerivAt {x : ℝ} (h₀ : 0<x) (hπ : x<π) :
    HasDerivAt (fun y => log (sin y)) (cos x/sin x) x :=
  (hasDerivAt_sin x).log (sin_pos_of_pos_of_lt_pi h₀ hπ).ne'

theorem cosine_div_sine_hasDerivAt {x : ℝ} (h₀ : 0<x) (hπ : x<π) :
    HasDerivAt (fun y => cos y/sin y) (-1/(sin x)^2) x := by
  convert (hasDerivAt_cos x).div (hasDerivAt_sin x)
    (sin_pos_of_pos_of_lt_pi h₀ hπ).ne' using 1
  congr 1
  linear_combination sin_sq_add_cos_sq x

theorem abs_cosine_div_sine {x : ℝ} (h₀ : 0<x) (hπ : x≤2*π/3) :
    |cos x/sin x|≤π/x := by
  have hs := (div_pos h₀ pi_pos).trans_le (sine_lower_two_thirds h₀.le hπ)
  rw [abs_div,abs_of_pos hs]
  calc
    _ ≤ 1/sin x := div_le_div_of_nonneg_right (abs_cos_le_one _) hs.le
    _ ≤ 1/(x/π) := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (sine_lower_two_thirds h₀.le hπ)
    _ = _ := by field_simp [h₀.ne',pi_ne_zero]

theorem cosine_div_sine_lipschitz {a x y : ℝ} (ha : 0<a)
    (hx : x∈Icc a (2*π/3)) (hy : y∈Icc a (2*π/3)) :
    |cos x/sin x-cos y/sin y|≤(π/a)^2*|x-y| := by
  let f (u : ℝ) := cos u/sin u
  let d (u : ℝ) := -1/(sin u)^2
  let s := Icc a (2*π/3)
  have hDeriv (u : ℝ) (hu : u∈s) : HasDerivWithinAt f (d u) s u :=
    (cosine_div_sine_hasDerivAt (ha.trans_le hu.1) (by linarith only [hu.2,pi_pos])).hasDerivWithinAt
  have hBound (u : ℝ) (hu : u∈s) : ‖d u‖≤(π/a)^2 := by
    have hSin : a/π≤sin u :=
      (div_le_div_of_nonneg_right hu.1 pi_pos.le).trans (sine_lower_two_thirds (ha.le.trans hu.1) hu.2)
    rw [Real.norm_eq_abs,show d u= -(1/(sin u)^2) by dsimp only [d]; ring,
      abs_neg,abs_of_nonneg (by positivity : 0≤1/(sin u)^2)]
    calc
      _ ≤ 1/(a/π)^2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) hSin 2)
      _ = _ := by field_simp [ha.ne',pi_ne_zero]
  simpa only [f,Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hBound (convex_Icc _ _) hy hx)

theorem log_sine_linear_remainder {a x y : ℝ} (ha : 0<a)
    (hx : x∈Icc a (2*π/3)) (hy : y∈Icc a (2*π/3)) :
    |log (sin x)-log (sin y)-(cos y/sin y)*(x-y)|≤(π/a)^2*(x-y)^2 := by
  let f (u : ℝ) := log (sin u)-(cos y/sin y)*u
  let d (u : ℝ) := cos u/sin u-cos y/sin y
  let s := uIcc x y
  have hSub : s⊆Icc a (2*π/3) := uIcc_subset_Icc hx hy
  have hDeriv (u : ℝ) (hu : u∈s) : HasDerivWithinAt f (d u) s u := by
    have h := log_sine_hasDerivAt (ha.trans_le (hSub hu).1) (by linarith only [(hSub hu).2,pi_pos])
    convert (h.sub ((hasDerivAt_id u).const_mul (cos y/sin y))).hasDerivWithinAt (s := s) using 1
    · rfl
    · exact congrArg (fun r : ℝ => cos u/sin u-r) (mul_one (cos y/sin y)).symm
  have hBound (u : ℝ) (hu : u∈s) : ‖d u‖≤(π/a)^2*|x-y| := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (π/a)^2*|u-y| := cosine_div_sine_lipschitz ha (hSub hu) hy
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using abs_sub_right_of_mem_uIcc hu)
        (sq_nonneg _)
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hBound
    (convex_uIcc x y) right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show f x-f y =
    log (sin x)-log (sin y)-(cos y/sin y)*(x-y) by dsimp only [f]; ring] at H
  simpa only [mul_assoc,← pow_two,sq_abs] using H

theorem log_sine_div_angle_hasDerivAt {x : ℝ} (hx : 0<x) (hπ : x<π) :
    HasDerivAt (fun y => log (sin y/y)) ((cos x*x-sin x)/(x*sin x)) x := by
  have hs := sin_pos_of_pos_of_lt_pi hx hπ
  convert ((hasDerivAt_sin x).div (hasDerivAt_id x) hx.ne').log (div_pos hs hx).ne' using 1
  · rfl
  · change (cos x*x-sin x)/(x*sin x) = (cos x*x-sin x*1)/x^2/(sin x/x)
    rw [mul_one,div_div,show x^2*(sin x/x)=x*sin x by
      rw [pow_two,mul_assoc,mul_comm x (sin x/x),div_mul_cancel₀ _ hx.ne']]

theorem abs_log_sine_div_angle_derivative {x : ℝ} (hx : 0<x) (hπ : x≤2*π/3) :
    |(cos x*x-sin x)/(x*sin x)|≤π*x := by
  let f (u : ℝ) := sin u-u*cos u
  let d (u : ℝ) := u*sin u
  let s := Icc (0:ℝ) x
  have hD (u : ℝ) : HasDerivAt f (d u) u := by
    convert (hasDerivAt_sin u).sub ((hasDerivAt_id u).mul (hasDerivAt_cos u)) using 1
    · rfl
    · change u*sin u=cos u-(1*cos u+u* -sin u)
      ring
  have hB (u : ℝ) (hu : u∈s) : ‖d u‖≤x^2 := by
    have hs : 0≤sin u := sin_nonneg_of_mem_Icc ⟨hu.1,by linarith only [hu.2,hπ,pi_pos]⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu.1 hs)]
    calc
      u*sin u ≤ u*u := mul_le_mul_of_nonneg_left (sin_le hu.1) hu.1
      _ ≤ x^2 := by rw [← pow_two]; exact pow_le_pow_left₀ hu.1 hu.2 2
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hD u).hasDerivWithinAt) hB (convex_Icc (0:ℝ) x)
    ⟨le_rfl,hx.le⟩ ⟨hx.le,le_rfl⟩
  have hNum : |cos x*x-sin x|≤x^3 := by
    rw [mul_comm (cos x) x,abs_sub_comm]
    simpa only [f,Real.norm_eq_abs,sin_zero,zero_mul,sub_zero,abs_of_nonneg hx.le,pow_succ _ 2] using H
  have hSin := sine_lower_two_thirds hx.le hπ
  have hs := (div_pos hx pi_pos).trans_le hSin
  rw [abs_div,abs_of_pos (mul_pos hx hs)]
  calc
    _ ≤ x^3/(x*sin x) := div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ x^3/(x*(x/π)) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hSin hx.le)
    _ = _ := by field_simp [hx.ne',pi_ne_zero]

theorem log_sine_div_angle_difference {x y A : ℝ}
    (hx : 0<x) (hy : 0<y) (hA : A≤2*π/3) (hxA : x≤A) (hyA : y≤A) :
    |log (sin x/x)-log (sin y/y)|≤π*A*|x-y| := by
  let S := Icc (min x y) A
  let f (u : ℝ) := log (sin u/u)
  let d (u : ℝ) := (cos u*u-sin u)/(u*sin u)
  have ha : 0<min x y := lt_min hx hy
  have hD (u : ℝ) (hu : u∈S) : HasDerivWithinAt f (d u) S u :=
    (log_sine_div_angle_hasDerivAt (ha.trans_le hu.1) (by linarith only [hu.2,hA,pi_pos])).hasDerivWithinAt
  have hB (u : ℝ) (hu : u∈S) : ‖d u‖≤π*A := by
    rw [Real.norm_eq_abs]
    exact (abs_log_sine_div_angle_derivative (ha.trans_le hu.1) (hu.2.trans hA)).trans
      (mul_le_mul_of_nonneg_left hu.2 pi_pos.le)
  simpa only [f,Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB (convex_Icc _ _)
      ⟨min_le_right _ _,hyA⟩ ⟨min_le_left _ _,hxA⟩)

end
end PersymmetricExtremals.Finite.CosineModel
