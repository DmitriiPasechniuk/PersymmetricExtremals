import PersymmetricExtremals.Chains.SineContinuum.CuspFormEta

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open UpperHalfPlane hiding I

noncomputable section

/-- The Fricke involution at level `a` on the complex upper half-plane. -/
def cuspFrickeMap (a : ℝ) (z : ℂ) : ℂ := -1 / ((a : ℂ) * z)

/-- The action of the matrix with rows `(1, 0)` and `(4, 1)`. -/
def cuspGamma (z : ℂ) : ℂ := z / (4 * z + 1)

/-- Inverse of the action of `cuspGamma`. -/
def cuspGammaInv (z : ℂ) : ℂ := z / (1 - 4 * z)

theorem cuspFrickeMap_im_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    0 < (cuspFrickeMap a z).im := by
  simpa [cuspFrickeMap] using UpperHalfPlane.im_pnat_div_pos 1 ⟨(a : ℂ) * z, by
    simpa [Complex.mul_im] using mul_pos ha hz⟩

private theorem sqrt_pow_twelve {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 12 = z ^ 6 := by
  rw [sqrt_eq_exp hz, ← exp_nat_mul]
  rw [show (12 : ℕ) * (log z / 2) = (6 : ℕ) * log z by push_cast; ring,
    exp_nat_mul, exp_log hz]

private theorem I_pow_six : I ^ 6 = -1 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, I_sq]
  norm_num

theorem cuspG_fricke {z : ℂ} (hz : 0 < z.im) :
    cuspG (cuspFrickeMap 4 z) = (-2 * I * z) ^ 6 * cuspG z := by
  have hz0 : z ≠ 0 := (show ℍ from ⟨z, hz⟩).ne_zero
  have h2 : 0 < (2 * z).im := by simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) hz
  have hs := ModularForm.eta_comp_eq_csqrt_I_inv
    (show (2 * z : ℂ) ∈ upperHalfPlaneSet from h2)
  change ModularForm.eta (-1 / (2 * z)) =
    (Complex.sqrt I)⁻¹ * (Complex.sqrt (2 * z) * ModularForm.eta (2 * z)) at hs
  have hc : (-2 * I * z) ^ 6 = -(2 * z) ^ 6 := by
    rw [show (-2 * I * z : ℂ) = (2 * z) * (-I) by ring, mul_pow, neg_pow,
      I_pow_six]
    norm_num
  rw [cuspFrickeMap, ofReal_ofNat, cuspG, cuspG,
    show (2 : ℂ) * (-1 / (4 * z)) = -1 / (2 * z) by field_simp [hz0]; ring,
    hs, mul_pow, mul_pow, inv_pow, sqrt_pow_twelve I_ne_zero, I_pow_six,
    sqrt_pow_twelve (mul_ne_zero (by norm_num) hz0), hc]
  simp [neg_mul]

theorem cuspGamma_eq_two_fricke {z : ℂ} (hz : 0 < z.im) :
    cuspGamma z = cuspFrickeMap 4 (cuspFrickeMap 4 z - 1) := by
  have hz0 : z ≠ 0 := (show ℍ from ⟨z, hz⟩).ne_zero
  have hd : (4 * z + 1 : ℂ) ≠ 0 := (show ℍ from ⟨_, by
    simpa [mul_im, add_im] using mul_pos (by norm_num : (0 : ℝ) < 4) hz⟩).ne_zero
  have hden : 4 * (cuspFrickeMap 4 z - 1) = -(4 * z + 1) / z := by
    rw [cuspFrickeMap, ofReal_ofNat]
    field_simp [hz0]
    ring
  change z / (4 * z + 1) = -1 / (4 * (cuspFrickeMap 4 z - 1))
  rw [hden]
  field_simp [hz0, hd]

theorem cuspG_gamma {z : ℂ} (hz : 0 < z.im) : cuspG (cuspGamma z) = (4 * z + 1) ^ 6 * cuspG z := by
  rw [cuspGamma_eq_two_fricke hz]
  have hv : 0 < (cuspFrickeMap 4 z - 1).im := by
    simpa [sub_im] using cuspFrickeMap_im_pos (by norm_num : (0 : ℝ) < 4) hz
  have hperiod : cuspG (cuspFrickeMap 4 z - 1) = cuspG (cuspFrickeMap 4 z) := by
    have ha := cuspG_add_half (cuspFrickeMap 4 z - 1)
    have hb := cuspG_add_half (cuspFrickeMap 4 z - 1 / 2)
    rw [show cuspFrickeMap 4 z - 1 + 1 / 2 = cuspFrickeMap 4 z - 1 / 2 by ring] at ha
    rw [sub_add_cancel] at hb
    linear_combination ha - hb
  rw [cuspG_fricke hv, hperiod, cuspG_fricke hz, ← mul_assoc, ← mul_pow]
  congr 2
  calc
    (-2 * I * (cuspFrickeMap 4 z - 1)) * (-2 * I * z) =
        4 * I ^ 2 * (cuspFrickeMap 4 z - 1) * z := by ring
    _ = 4 * z + 1 := by
      rw [I_sq, cuspFrickeMap, ofReal_ofNat]
      field_simp [(show ℍ from ⟨z, hz⟩).ne_zero]
      ring

theorem cuspFricke_quarter_identity {z : ℂ} (hz : 0 < z.im) :
    1 / 4 + cuspFrickeMap 16 z = cuspGammaInv (z + 1 / 4) + 1 / 2 := by
  have hz0 : z ≠ 0 := (show ℍ from ⟨z, hz⟩).ne_zero
  rw [cuspFrickeMap, ofReal_ofNat, cuspGammaInv, show 1 - 4 * (z + 1 / 4) = -4 * z by ring]
  field_simp [hz0]
  ring

theorem cuspTwist_fricke_chain {z : ℂ} (hz : 0 < z.im) :
    cuspTwist (cuspFrickeMap 16 z) =
      -I * cuspG (cuspGammaInv (z + 1 / 4) + 1 / 2) ∧
    -I * cuspG (cuspGammaInv (z + 1 / 4) + 1 / 2) =
      I * (-4 * z) ^ 6 * cuspG (z + 1 / 4) ∧
    I * (-4 * z) ^ 6 * cuspG (z + 1 / 4) = -(4 * z) ^ 6 * cuspTwist z := by
  have hz0 : z ≠ 0 := (show ℍ from ⟨z, hz⟩).ne_zero
  have hi := cuspFrickeMap_im_pos (by norm_num : (0 : ℝ) < 16) hz
  let u := cuspGammaInv (z + 1 / 4)
  have hu' : u = cuspFrickeMap 16 z - 1 / 4 := by
    have h := cuspFricke_quarter_identity hz
    change 1 / 4 + cuspFrickeMap 16 z = u + 1 / 2 at h
    linear_combination -h
  have hu : 0 < u.im := by simpa [hu', sub_im, Complex.div_im, Complex.normSq] using hi
  have hγ : cuspGamma u = z + 1 / 4 := by
    rw [cuspGamma, hu', cuspFrickeMap, ofReal_ofNat]
    have hd : (4 * (-1 / (16 * z) - 1 / 4) + 1 : ℂ) = -1 / (4 * z) := by
      field_simp [hz0]
      ring
    rw [hd]
    field_simp [hz0]
    ring
  have hcoef : (-4 * z) * (4 * u + 1) = 1 := by
    rw [hu', cuspFrickeMap, ofReal_ofNat]
    field_simp [hz0]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cuspTwist_eq_shift hi, add_comm, cuspFricke_quarter_identity hz]
  · change -I * cuspG (u + 1 / 2) = _
    rw [cuspG_add_half, ← hγ, cuspG_gamma hu]
    calc
      _ = I * ((-4 * z) * (4 * u + 1)) ^ 6 * cuspG u := by rw [hcoef]; ring
      _ = _ := by rw [mul_pow]; ring
  · rw [cuspG_add_quarter hz]
    rw [show (-4 * z : ℂ) = -(4*z) by ring, neg_pow]
    norm_num only [show (-1 : ℂ) ^ 6 = 1 by norm_num, one_mul]
    linear_combination ((4 * z) ^ 6 * cuspTwist z) * I_sq

theorem cuspTwist_fricke {z : ℂ} (hz : 0 < z.im) :
    cuspTwist (cuspFrickeMap 16 z) = -(4 * z) ^ 6 * cuspTwist z :=
  let h := cuspTwist_fricke_chain hz
  h.1.trans (h.2.1.trans h.2.2)

/-- The point of height `y` on the imaginary axis. -/
def cuspImaginary (y : ℝ) : ℂ := I * (y : ℂ)

@[simp] theorem cuspImaginary_im (y : ℝ) : (cuspImaginary y).im = y := by
  simp [cuspImaginary, mul_im]

theorem cuspFrickeMap_imaginary {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    cuspFrickeMap a (cuspImaginary y) = cuspImaginary (1 / (a * y)) := by
  rw [cuspFrickeMap, cuspImaginary, cuspImaginary, ofReal_div, ofReal_one, ofReal_mul]
  field_simp [ofReal_ne_zero.mpr ha.ne', ofReal_ne_zero.mpr hy.ne', I_ne_zero]
  ring_nf
  rw [I_sq]

theorem cuspG_imaginary_fricke {y : ℝ} (hy : 0 < y) :
    cuspG (cuspImaginary (1 / (4 * y))) = (2 * (y : ℂ)) ^ 6 * cuspG (cuspImaginary y) := by
  have h := cuspG_fricke (z := cuspImaginary y) (by simpa using hy)
  rw [cuspFrickeMap_imaginary (by norm_num) hy] at h
  have hfactor : -2 * I * cuspImaginary y = 2 * (y : ℂ) := by
    unfold cuspImaginary
    linear_combination (-2 * (y : ℂ)) * I_sq
  rw [hfactor] at h
  exact h

theorem cuspTwist_imaginary_fricke {y : ℝ} (hy : 0 < y) :
    cuspTwist (cuspImaginary (1 / (16 * y))) = (4 * (y : ℂ)) ^ 6 * cuspTwist (cuspImaginary y) := by
  have h := cuspTwist_fricke (z := cuspImaginary y) (by simpa using hy)
  rw [cuspFrickeMap_imaginary (by norm_num) hy] at h
  rw [h]
  rw [cuspImaginary, show 4 * (I * (y : ℂ)) = I * (4 * y) by ring, mul_pow, I_pow_six]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
