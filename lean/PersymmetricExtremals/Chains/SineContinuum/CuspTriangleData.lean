import PersymmetricExtremals.Chains.SineContinuum.CuspHalfPlanePrimitive
import PersymmetricExtremals.Chains.SineContinuum.CuspMellin

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter MeasureTheory
open scoped Real Topology

noncomputable section

/-- The differential on the vertical side starting at (1/4). -/
def cuspTriangleMinus (z : ℂ) : ℂ := cuspG z * (z-1/4)^2

/-- The pullback to the imaginary axis along the circular side. -/
def cuspTrianglePlus (z : ℂ) : ℂ := cuspG z * (z+1/4)^2

private theorem four_z_add_one_ne_zero {z : ℂ} (hz : 0 < z.im) :
    4*z+1 ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [Complex.mul_im] at he
  linarith

theorem cuspGamma_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (cuspGamma z).im := by
  rw [cuspGamma_eq_two_fricke hz]
  have h := cuspFrickeMap_im_pos (by norm_num : (0:ℝ)<4) hz
  apply cuspFrickeMap_im_pos (by norm_num : (0:ℝ)<4)
  simpa only [sub_im, one_im, sub_zero] using h

theorem cuspGamma_hasDerivAt {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt cuspGamma ((4*z+1)^2)⁻¹ z := by
  have h := (hasDerivAt_id z).div (((hasDerivAt_id z).const_mul 4).add_const 1)
    (four_z_add_one_ne_zero hz)
  change HasDerivAt cuspGamma _ z at h
  refine h.congr_deriv ?_
  simp only [id, mul_one, one_mul]
  rw [← one_div]
  congr 1
  ring

theorem cuspGamma_quarter_shift {z : ℂ} (hz : 0 < z.im) :
    cuspGamma z - 1/4 = -1/(4*(4*z+1)) := by
  let w := 4*z+1
  have hw : w ≠ 0 := four_z_add_one_ne_zero hz
  change z/w-1/4 = -1/(4*w)
  field_simp [hw]
  dsimp [w]
  ring

theorem cuspTriangle_circular_pullback {z : ℂ} (hz : 0 < z.im) :
    cuspTriangleMinus (cuspGamma z) * ((4*z+1)^2)⁻¹ = cuspTrianglePlus z := by
  dsimp only [cuspTriangleMinus, cuspTrianglePlus]
  rw [cuspG_gamma hz, cuspGamma_quarter_shift hz]
  field_simp [four_z_add_one_ne_zero hz]

theorem cuspGamma_imaginary_coordinates (y : ℝ) :
    (cuspGamma (cuspImaginary y)).re = (4*y^2)/(16*y^2+1) ∧
    (cuspGamma (cuspImaginary y)).im = y/(16*y^2+1) := by
  have hre : (4*cuspImaginary y+1).re = 1 := by simp [cuspImaginary, Complex.mul_re]
  have him : (4*cuspImaginary y+1).im = 4*y := by simp [cuspImaginary, Complex.mul_im]
  have hre' : (cuspImaginary y).re = 0 := by simp [cuspImaginary, Complex.mul_re]
  have him' : (cuspImaginary y).im = y := by simp [cuspImaginary, Complex.mul_im]
  have hn : normSq (4*cuspImaginary y+1) = 16*y^2+1 := by
    rw [normSq_apply, hre, him]
    ring
  unfold cuspGamma
  rw [Complex.div_re, Complex.div_im, hn, hre, him, hre', him']
  constructor <;> ring

theorem cuspGamma_imaginary_semicircle (y : ℝ) (hy : 0 < y) :
    0 < (cuspGamma (cuspImaginary y)).im ∧
    ((cuspGamma (cuspImaginary y)).re - 1/8)^2 + (cuspGamma (cuspImaginary y)).im^2 =
      (1/8)^2 := by
  obtain ⟨hre, him⟩ := cuspGamma_imaginary_coordinates y
  rw [hre, him]
  refine ⟨by positivity, ?_⟩
  have hd : 16*y^2+1 ≠ 0 := by positivity
  field_simp
  ring

theorem cuspGamma_left_horocycle (Y : ℝ) (hY : 0 < Y) :
    cuspGamma (cuspImaginary (1/(4*Y))) = cuspFrickeMap 4 (cuspImaginary Y-1) := by
  have h : 0 < (1/(4*Y):ℝ) := by positivity
  rw [cuspGamma_eq_two_fricke (z := cuspImaginary (1/(4*Y))) (by simpa using h),
    cuspFrickeMap_imaginary (by norm_num) h]
  rw [show (1/(4*(1/(4*Y)))) = Y by field_simp]

theorem cuspGamma_right_horocycle (Y : ℝ) (hY : 0 < Y) :
    cuspGamma (cuspImaginary Y-1/4) = 1/4+cuspImaginary (1/(16*Y)) := by
  have hi : (4*I*(Y:ℂ)) ≠ 0 := by exact mul_ne_zero (by simp) (ofReal_ne_zero.mpr hY.ne')
  rw [cuspGamma,cuspImaginary,cuspImaginary,ofReal_div,ofReal_mul,ofReal_ofNat,ofReal_one,
    show (4*(I*(Y:ℂ)-1/4)+1) = 4*I*(Y:ℂ) by ring]
  field_simp
  ring_nf
  field_simp [ofReal_ne_zero.mpr hY.ne']
  linear_combination -16*I_sq

theorem cuspFricke_hasDerivAt {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (cuspFrickeMap 4) (1/(4*z^2)) z := by
  have hz₀ : z ≠ 0 := by intro h; rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  have hd : (4:ℂ)*z ≠ 0 := mul_ne_zero (by norm_num) hz₀
  have hD : HasDerivAt (fun w : ℂ => 4*w) 4 z :=
    (hasDerivAt_id z).const_mul 4 |>.congr_deriv (by ring)
  have h := ((hasDerivAt_inv hd).comp z hD).neg
  have hv : (fun w : ℂ => -1/(4*w)) =
      -(Inv.inv ∘ (fun w : ℂ => 4*w)) := by
    ext w
    simp only [Pi.neg_apply, Function.comp_apply, neg_div, one_div]
  change HasDerivAt (fun w : ℂ => -1/(4*w)) _ z
  rw [hv]
  apply h.congr_deriv
  field_simp [hz₀]

theorem cuspTriangle_fricke_pullback {z : ℂ} (hz : 0 < z.im) :
    cuspTriangleMinus (cuspFrickeMap 4 z) * (1/(4*z^2)) =
      -cuspG z * z^2 * (1+z)^2 := by
  have hz₀ : z ≠ 0 := by intro h; rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  rw [cuspTriangleMinus, cuspG_fricke hz, cuspFrickeMap, ofReal_ofNat]
  have hI : I^6 = -1 := by
    rw [show (6:ℕ) = 2*3 by decide, pow_mul, I_sq]
    norm_num
  rw [show (-2*I*z)^6 = -64*z^6 by rw [mul_pow, mul_pow, hI]; ring]
  field_simp
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
