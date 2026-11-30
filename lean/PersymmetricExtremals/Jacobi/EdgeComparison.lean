import PersymmetricExtremals.Jacobi.EdgeZeroBound
import PersymmetricExtremals.Jacobi.ScaledSpectrum
import Mathlib.Analysis.Real.Pi.Bounds

namespace PersymmetricExtremals

open Real Set
noncomputable section

def angleErrorConstant (β : ℝ) : ℝ := |1/4-β^2|/(2*sqrt (β+1))

def firstAngleConstant (β : ℝ) : ℝ := π/2 + angleErrorConstant β

theorem angleErrorConstant_nonneg (β : ℝ) : 0 ≤ angleErrorConstant β :=
  div_nonneg (abs_nonneg _) (by positivity)

theorem firstAngleConstant_pos (β : ℝ) : 0 < firstAngleConstant β :=
  add_pos_of_pos_of_nonneg (by positivity) (angleErrorConstant_nonneg β)

theorem shiftedSize_lower {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    (3/4:ℝ)*(n:ℝ) ≤ shiftedSize β n := by
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  unfold shiftedSize
  linarith

private theorem tan_half_far_bound {t : ℝ} (ht : t ∈ Ioo 0 π) :
    tan (t/2) ≤ 2/(π-t) := by
  let d := (π-t)/2
  have hd : 0 < d := by dsimp [d]; linarith [ht.2]
  have hlt : d < π/2 := by dsimp [d]; linarith [ht.1]
  calc
    tan (t/2) = (tan d)⁻¹ := by
      rw [show t/2 = π/2-d by dsimp [d]; ring, tan_pi_div_two_sub]
    _ ≤ d⁻¹ := inv_anti₀ hd (le_tan hd.le hlt)
    _ = _ := by dsimp [d]; exact inv_div _ _

private theorem tan_half_near_bound {t : ℝ} (ht : t ∈ Ioo 0 π) (hc : t ≤ 2*π/3) :
    tan (t/2) ≤ t := by
  have hcos : 1/2 ≤ cos (t/2) := by
    rw [← cos_pi_div_three]
    apply strictAntiOn_cos.antitoneOn
    · exact ⟨by linarith [ht.1],by linarith [ht.2,pi_pos]⟩
    · constructor <;> linarith [pi_pos]
    · linarith
  rw [tan_eq_sin_div_cos]
  apply (div_le_iff₀ (by linarith : 0 < cos (t/2))).mpr
  exact (sin_le (by linarith [ht.1])).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hcos ht.1.le])

theorem edgeAngle_far_remainder {β : ℝ} (hβ : -1 < β) (n : ℕ) (i : Fin (n+1)) :
    |edgeAngle hβ i - modelAngle β i| ≤
      |1/4-β^2|/(shiftedSize β (n+1)^2*(π-edgeAngle hβ i)) ∧
    |1/4-β^2|/(shiftedSize β (n+1)^2*(π-edgeAngle hβ i)) ≤
      angleErrorConstant β / shiftedSize β (n+1) := by
  let r := shiftedSize β (n+1)
  let d := 2 * sqrt (β+1)
  let t := edgeAngle hβ i
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have hd : 0 < d := mul_pos (by norm_num) (sqrt_pos.mpr (by linarith))
  have ht := (edgeAngle_properties hβ i).1
  refine ⟨?_,?_⟩
  · calc
      _ ≤ |1/4-β^2|/(2*r^2) * tan (t/2) := edgeAngle_error hβ n i
      _ ≤ |1/4-β^2|/(2*r^2) * (2/(π-t)) :=
        mul_le_mul_of_nonneg_left (tan_half_far_bound ht) (by positivity)
      _ = _ := by
        change |(1/4:ℝ)-β^2|/(2*r^2)*(2/(π-t)) = |(1/4:ℝ)-β^2|/(r^2*(π-t))
        field_simp [hr.ne', (sub_pos.mpr ht.2).ne']
  · change |1/4-β^2|/(r^2*(π-t)) ≤ (|1/4-β^2|/d)/r
    rw [div_div]
    have hden : d*r ≤ r^2*(π-t) := by
      have h := (div_le_iff₀ hr).mp (edgeAngle_far hβ i)
      nlinarith only [mul_le_mul_of_nonneg_left h hr.le]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hd hr) hden

theorem edgeAngle_global_error {β : ℝ} (hβ : -1 < β) (n : ℕ) (i : Fin (n+1)) :
    |edgeAngle hβ i - modelAngle β i| ≤ angleErrorConstant β / shiftedSize β (n+1) :=
  (edgeAngle_far_remainder hβ n i).1.trans (edgeAngle_far_remainder hβ n i).2

theorem firstAngle_bound {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    edgeAngle hβ (0 : Fin (n+1)) ≤ firstAngleConstant β / shiftedSize β (n+1) := by
  have h := (le_abs_self _).trans (edgeAngle_global_error hβ n 0)
  simp only [modelAngle, Fin.val_zero, Nat.cast_zero, zero_add] at h
  rw [show (1/2:ℝ)*π = π/2 by ring] at h
  rw [firstAngleConstant, add_div]
  linarith

theorem edgeAngle_near_error {β : ℝ} (hβ : -1 < β) (n : ℕ) (i : Fin (n+1))
    (hi : edgeAngle hβ i ≤ 2*π/3) :
    |edgeAngle hβ i - modelAngle β i| ≤
      (|1/4-β^2|/(2*shiftedSize β (n+1)^2)) * edgeAngle hβ i :=
  (edgeAngle_error hβ n i).trans
    (mul_le_mul_of_nonneg_left (tan_half_near_bound (edgeAngle_properties hβ i).1 hi) (by positivity))

theorem edgeAngle_near_relative {β : ℝ} (hβ : -1 < β) (n : ℕ) (i : Fin (n+1))
    (hi : edgeAngle hβ i ≤ 2*π/3) :
    |edgeAngle hβ i / modelAngle β i - 1| ≤
      (|1/4-β^2| *(1+2*angleErrorConstant β/π)/2) / shiftedSize β (n+1)^2 := by
  let r := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let z := modelAngle β i
  let C := |(1/4:ℝ)-β^2|/(2*r^2)
  let E := angleErrorConstant β
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have hE : 0 ≤ E := angleErrorConstant_nonneg β
  have hz : π/(2*r) ≤ z := by
    change π/(2*r) ≤ ((i.val:ℝ)+1/2)*π/r
    calc
      _ = (π/2)/r := (div_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le]) hr.le
  have hzpos : 0 < z := (div_pos pi_pos (by positivity)).trans_le hz
  have ht : t ≤ z+E/r := by
    linarith only [(le_abs_self (t-z)).trans (edgeAngle_global_error hβ n i)]
  have hratio : t/z ≤ 1+2*E/π := by
    apply (div_le_iff₀ hzpos).mpr
    have h := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*E/π by positivity)
    have he : (2*E/π)*(π/(2*r)) = E/r := by field_simp [pi_ne_zero, hr.ne']
    rw [he] at h
    linarith only [ht,h]
  have h := (div_le_div_of_nonneg_right (edgeAngle_near_error hβ n i hi) hzpos.le)
  change |t/z-1| ≤ _
  rw [show t/z-1 = (t-z)/z by rw [sub_div, div_self hzpos.ne'],
    abs_div, abs_of_pos hzpos]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ C*t/z := h
    _ = C*(t/z) := by ring
    _ ≤ C*(1+2*E/π) := mul_le_mul_of_nonneg_left hratio hC
    _ = _ := by dsimp [C,E,r]; ring

theorem log_sinc_bound {x : ℝ} (hx : x ∈ Icc 0 (π/3)) :
    |log (sin x/x)| ≤ x^2 := by
  rcases hx.1.eq_or_lt with h | hx₀
  · subst x
    simp
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ (by linarith [hx.2,pi_pos])
  have hsin : sin x/x ≤ 1 := (div_le_one hx₀).mpr (sin_le hx₀.le)
  rw [abs_of_nonpos (log_nonpos (div_nonneg hs.le hx₀.le) hsin), log_div hs.ne' hx₀.ne',
    neg_sub, ← log_div hx₀.ne' hs.ne']
  have hl := log_le_sub_one_of_pos (div_pos hx₀ hs)
  have hp := mul_le_sin hx₀.le (by linarith [hx.2,pi_pos] : x ≤ π/2)
  have hb : x ≤ (π/2)*sin x := by
    have h := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ π/2)
    convert h using 1
    field_simp [pi_ne_zero]
  have hL : x/sin x - 1 ≤ x^2 := by
    rw [show x/sin x - 1 = (x-sin x)/sin x by field_simp [hs.ne']]
    apply (div_le_iff₀ hs).mpr
    have he := sin_ge_sub_cube hx₀.le
    have hf := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ x^2)
    have hg := mul_le_mul_of_nonneg_right (show π/2 ≤ 6 by linarith [pi_lt_four])
      (mul_nonneg (sq_nonneg x) hs.le)
    nlinarith only [he, hf, hg]
  exact hl.trans hL

end
end PersymmetricExtremals
