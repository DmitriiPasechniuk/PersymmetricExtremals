import PersymmetricExtremals.Chains.SineContinuum.NomeInversion

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set

noncomputable section

/-- The logarithmic endpoint estimate with the constant 16 in display (3.5). -/
theorem hypergeometricF_endpoint_log :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ p ∈ Ioo 0 δ,
      |hypergeometricF (1 - p) - (1 / π) * log (16 / p)| ≤ C * p * |log p| := by
  let v₀ := log (4 : ℝ) / π
  have hv₀ : 0 < v₀ := div_pos (log_pos (by norm_num)) pi_pos
  let p₀ := thetaTwo v₀^4 / thetaThree v₀^4
  obtain ⟨hp₀, hp₀₁, _, _, hp₀r⟩ := hypergeometric_theta_inversion hv₀
  have hp₀mem : p₀ ∈ Ioo 0 1 := ⟨hp₀, hp₀₁⟩
  have hp₀ratio : periodRatio p₀ = v₀ := by
    unfold periodRatio
    rw [hp₀r, mul_div_cancel_right₀ _ (hypergeometricF_pos (Ioo_subset_Ico_self hp₀mem)).ne']
  let δ := min p₀ (exp (-1 : ℝ))
  let C := (9 * (log 16 + 6) + 20) / π
  have hlog16 : 0 ≤ log (16 : ℝ) := log_nonneg (by norm_num)
  refine ⟨δ, lt_min hp₀ (exp_pos _), C, by dsimp [C]; positivity, ?_⟩
  intro p hp
  have hp0 := hp.1
  have hpp₀ : p < p₀ := hp.2.trans_le (min_le_left _ _)
  have hp1 : p < 1 := hpp₀.trans hp₀₁
  let v := periodRatio p
  let q := exp (-π * v)
  let A := sigma₁ q
  let B := thetaThree v
  have hv : 0 < v := periodRatio_pos ⟨hp0, hp1⟩
  have hv' : v₀ < v := by
    rw [← hp₀ratio]
    exact periodRatio_strictAntiOn ⟨hp0, hp1⟩ hp₀mem hpp₀
  have hq : 0 < q := exp_pos _
  have hq₁ : q ≤ 1 / 4 := by
    have hh : -π * v ≤ -log (4 : ℝ) := by
      have h := (div_lt_iff₀ pi_pos).mp hv'
      nlinarith
    exact (exp_le_exp.mpr hh).trans_eq (by rw [exp_neg, exp_log (by norm_num)]; norm_num)
  have hq' : q < 1 := by linarith
  have hA₀ : 1 ≤ A := sigma₁_lower hq.le hq'
  have hB₀ : 1 ≤ B := by linarith [(thetaThree_bounds hv).1]
  have hB₁ : B - 1 ≤ 3 * q := by
    have h := (thetaThree_bounds hv).2
    change B - 1 ≤ 2 * q / (1 - q) at h
    apply h.trans
    apply (div_le_iff₀ (sub_pos.mpr hq')).mpr
    nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - 3 * q by linarith)]
  have hA₁ : A - 1 ≤ 2 * q := by
    have h := sigma₁_upper hq.le hq'
    have h' : (1 - q)⁻¹ ≤ 1 + 2 * q := by
      rw [← one_div]
      apply (div_le_iff₀ (sub_pos.mpr hq')).mpr
      nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - 2 * q by linarith)]
    linarith [h.trans h']
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨hpθ, _, hf⟩ := theta_from_periodRatio ⟨hp0, hp1⟩
  change p = thetaTwo v^4 / B^4 at hpθ
  change hypergeometricF p = B^2 at hf
  have hpq : p = 16 * q * (A / B)^4 := by
    rw [hpθ, thetaTwo_sigma₁ hv, mul_pow, mul_pow, ← exp_nat_mul]
    have he : (4 : ℝ) * (-(π * v) / 4) = -π * v := by ring
    norm_num
    rw [he]
    have hqdef : exp (-(π * v)) = q := by dsimp [q]; congr 1; ring
    rw [hqdef]
    change 16 * q * A^4 / B^4 = _
    rw [div_pow, mul_div_assoc]
  have hqp : q ≤ p := by
    have hAB : B ≤ 2 * A := by linarith
    have h : (1/2 : ℝ) ≤ A / B := by
      apply (le_div_iff₀ hBpos).mpr
      linarith
    have h' := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1/2 by norm_num) h 4
    rw [hpq]
    have hx := mul_le_mul_of_nonneg_left h' (show 0 ≤ 16 * q by positivity)
    norm_num at hx
    linarith
  let L := log (p / (16 * q))
  have hLdef : L = 4 * (log A - log B) := by
    dsimp only [L]
    have h : p / (16 * q) = (A / B)^4 := by rw [hpq, mul_div_cancel_left₀ _ (by positivity)]
    rw [h, log_pow, log_div hApos.ne' hBpos.ne']
    norm_num
  have hL : |L| ≤ 20 * q := by
    rw [hLdef, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have ha0 : 0 ≤ log A := log_nonneg hA₀
    have hb0 : 0 ≤ log B := log_nonneg hB₀
    have haa := (log_le_sub_one_of_pos hApos).trans hA₁
    have hbb := (log_le_sub_one_of_pos hBpos).trans hB₁
    have hd : |log A - log B| ≤ 5 * q := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hvlog : π * v = log (16 / p) + L := by
    dsimp [L]
    rw [← log_mul (div_ne_zero (by norm_num) hp0.ne') (div_ne_zero hp0.ne' (by positivity))]
    have h : (16 / p) * (p / (16 * q)) = q⁻¹ := by
      field_simp [hp0.ne', hq.ne']
    rw [h, log_inv]
    simp [q]
  have hplog : 1 ≤ |log p| := by
    rw [abs_of_neg (log_neg hp0 hp1)]
    have h := hp.2.trans_le (min_le_right _ _)
    have h' := log_lt_log hp0 h
    rw [log_exp] at h'
    linarith
  have hvupper : π * v ≤ (log 16 + 6) * |log p| := by
    rw [hvlog, log_div (by norm_num : (16 : ℝ) ≠ 0) hp0.ne']
    have hL' := (le_abs_self L).trans hL
    have hh := mul_le_mul_of_nonneg_left hplog (by linarith : 0 ≤ log 16 + 5)
    rw [abs_of_neg (log_neg hp0 hp1)] at *
    linarith
  have hBs : 0 ≤ B^2 - 1 := by nlinarith
  have hBs' : B^2 - 1 ≤ 9*q := by
    have ht := mul_le_mul hB₁ (show B + 1 ≤ 3 by linarith)
      (by linarith) (by positivity : 0 ≤ 3*q)
    nlinarith
  have hF : hypergeometricF (1 - p) = v * B^2 := by
    rw [← hf]
    exact (div_mul_cancel₀ _ (hypergeometricF_pos ⟨hp0.le, hp1⟩).ne').symm
  have hscaled : π * (hypergeometricF (1-p) - (1/π) * log (16/p)) =
      π * v * (B^2 - 1) + L := by
    rw [hF]
    have h : π * (1 / π) = 1 := mul_div_cancel₀ _ pi_ne_zero
    have h' : π * (1/π * log (16/p)) = log (16/p) := by rw [← mul_assoc, h, one_mul]
    rw [mul_sub, h']
    linear_combination hvlog
  have hbound : |π * v * (B^2 - 1) + L| ≤ (9 * (log 16 + 6) + 20) * q * |log p| := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg pi_pos.le hv.le) hBs)]
    have ht := mul_le_mul hvupper hBs' hBs (by positivity : 0 ≤ (log 16 + 6) * |log p|)
    have ht' := mul_le_mul_of_nonneg_left hplog (show 0 ≤ 20*q by positivity)
    nlinarith
  rw [← hscaled, abs_mul, abs_of_pos pi_pos] at hbound
  have hconst : 0 ≤ 9 * (log 16 + 6) + 20 := by positivity
  apply (mul_le_mul_iff_of_pos_left pi_pos).mp
  calc
    π * |hypergeometricF (1-p) - (1/π) * log (16/p)| ≤
        (9 * (log 16 + 6) + 20) * q * |log p| := hbound
    _ ≤ (9 * (log 16 + 6) + 20) * p * |log p| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp hconst) (abs_nonneg _)
    _ = π * (C * p * |log p|) := by dsimp [C]; field_simp [pi_ne_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
