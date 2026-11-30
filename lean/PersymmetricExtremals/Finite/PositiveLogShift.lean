import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

/-- Quadratic remainder for a fixed translation of a positive logarithm. -/
theorem positive_log_shift_remainder {a : ℝ} (ha : 0<a) (j : ℕ) :
    let c := min (1:ℝ) a
    |log ((j:ℝ)+a)-log ((j:ℝ)+1)-(a-1)/((j:ℝ)+1)|≤
      ((a-1)^2/c^2)/((j:ℝ)+1)^2 := by
  dsimp only
  let c := min (1:ℝ) a
  let x := (j:ℝ)+a
  let y := (j:ℝ)+1
  let p := c*y
  let S := uIcc x y
  let f (t : ℝ) := log t-t/y
  let d (t : ℝ) := t⁻¹-y⁻¹
  have hj : 0≤(j:ℝ) := by positivity
  have hc : 0<c := lt_min zero_lt_one ha
  have hy : 0<y := by dsimp only [y]; positivity
  have hp : 0<p := mul_pos hc hy
  have hcy : p≤y := by simpa only [p,one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) a) hy.le
  have hcx : p≤x := by
    change c*((j:ℝ)+1)≤(j:ℝ)+a
    rw [mul_add,mul_one]
    exact add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) a) hj) (min_le_right (1:ℝ) a)
  have hPos (t : ℝ) (ht : t∈S) : p≤t := (le_min hcx hcy).trans ht.1
  have hD (t : ℝ) (ht : t∈S) : HasDerivWithinAt f (d t) S t := by
    have ht₀ := hp.trans_le (hPos t ht)
    convert ((hasDerivAt_log ht₀.ne').sub ((hasDerivAt_id t).div_const y)).hasDerivWithinAt
      (s := S) using 1
    · rfl
    · change t⁻¹-y⁻¹ = t⁻¹-1/y
      rw [one_div]
  have hB (t : ℝ) (ht : t∈S) : ‖d t‖≤|x-y|/p^2 := by
    have ht₀ := hp.trans_le (hPos t ht)
    have hEq : d t = (y-t)/(t*y) := by dsimp only [d]; field_simp [ht₀.ne',hy.ne']
    rw [Real.norm_eq_abs,hEq,abs_div,abs_of_pos (mul_pos ht₀ hy)]
    calc
      _ ≤ |x-y|/(t*y) := div_le_div_of_nonneg_right
        (by simpa only [abs_sub_comm] using abs_sub_right_of_mem_uIcc ht) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hp)
        (by rw [pow_two]; exact mul_le_mul (hPos t ht) hcy hp.le ht₀.le)
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB (convex_uIcc x y)
    right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    show f x-f y=log x-log y-(a-1)/y by dsimp only [f,x,y]; ring,
    show x-y=a-1 by dsimp only [x,y]; ring] at H
  calc
    _ ≤ |a-1|/p^2*|a-1| := H
    _ = _ := by
      dsimp only [p,y]
      rw [div_mul_eq_mul_div,← pow_two,sq_abs,mul_pow,← div_div]

end
end PersymmetricExtremals.Finite.CosineModel
