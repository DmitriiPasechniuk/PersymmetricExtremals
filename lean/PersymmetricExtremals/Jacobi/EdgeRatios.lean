import PersymmetricExtremals.Jacobi.EdgeComparison

namespace PersymmetricExtremals

open Real Set
noncomputable section

variable {β : ℝ} (hβ : -1 < β) (n : ℕ)

theorem halfAngle_sin_pos (i : Fin (n+1)) : 0 < sin (edgeAngle hβ i/2) := by
  have h := (edgeAngle_properties hβ i).1
  exact sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2,pi_pos])

theorem edgeResolvent_sqrt_ratio (i : Fin (n+1)) :
    sqrt (edgeResolventSpectrum hβ (n+1) i.val / edgeResolventSpectrum hβ (n+1) 0) =
      sin (edgeAngle hβ (0:Fin (n+1))/2) / sin (edgeAngle hβ i/2) := by
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h₀ := halfAngle_sin_pos hβ n (0:Fin (n+1))
  have hi := halfAngle_sin_pos hβ n i
  rw [edgeResolvent_sin_formula hβ i]
  rw [show edgeResolventSpectrum hβ (n+1) 0 =
    1/(2*((n+1:ℕ):ℝ)^2*sin (edgeAngle hβ (0:Fin (n+1))/2)^2) from
      edgeResolvent_sin_formula hβ (0:Fin (n+1))]
  have he :
      (1/(2*((n+1:ℕ):ℝ)^2*sin (edgeAngle hβ i/2)^2)) /
      (1/(2*((n+1:ℕ):ℝ)^2*sin (edgeAngle hβ (0:Fin (n+1))/2)^2)) =
      (sin (edgeAngle hβ (0:Fin (n+1))/2) / sin (edgeAngle hβ i/2))^2 := by
    field_simp [hn, h₀.ne', hi.ne']
  rw [he, sqrt_sq (div_nonneg h₀.le hi.le)]

include hβ in
theorem modelAngle_ratio (i : Fin (n+1)) :
    modelAngle β (0 : Fin (n+1)) / modelAngle β i = 1/(2*(i.val:ℝ)+1) := by
  have h := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  have hi : 0 < (i.val:ℝ)+1/2 := by positivity
  simp only [modelAngle,Fin.val_zero,Nat.cast_zero,zero_add]
  field_simp [pi_ne_zero, h, hi.ne']

private theorem modelAngle_pos (hβ : -1 < β) (i : Fin (n+1)) : 0 < modelAngle β i :=
  div_pos (mul_pos (by positivity) pi_pos) (shiftedSize_pos hβ (Nat.succ_pos n))

private theorem sin_ratio_remainder {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    |sin x/sin y-x/y| ≤ (π/6)*x*y := by
  have hy₀ := hx.trans_le hxy
  have hs := sin_pos_of_pos_of_lt_pi hy₀ (by linarith [pi_pos])
  have hchord : y ≤ (π/2)*sin y := by
    have h := mul_le_mul_of_nonneg_left (mul_le_sin hy₀.le hy) (by positivity : 0 ≤ π/2)
    convert h using 1
    field_simp [pi_ne_zero]
  have hA : |(sin x-x)/sin y| ≤ (π/12)*x*y := by
    rw [abs_div, abs_of_pos hs, abs_of_nonpos (sub_nonpos.mpr (sin_le hx.le))]
    apply (div_le_iff₀ hs).mpr
    have ha := sin_ge_sub_cube hx.le
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 2) hx.le
    have hc := mul_le_mul_of_nonneg_left hchord (show 0 ≤ x*y by positivity)
    nlinarith only [ha, hb, hc]
  have hB : |x*(y-sin y)/(y*sin y)| ≤ (π/12)*x*y := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hx.le (sub_nonneg.mpr (sin_le hy₀.le))) (by positivity))]
    apply (div_le_iff₀ (mul_pos hy₀ hs)).mpr
    have ha := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hy₀.le) hx.le
    have hb := mul_le_mul_of_nonneg_left hchord (show 0 ≤ x*y^2 by positivity)
    nlinarith only [ha, hb]
  rw [show sin x/sin y-x/y = (sin x-x)/sin y + x*(y-sin y)/(y*sin y) by
    field_simp [hy₀.ne', hs.ne']; ring]
  exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))

theorem edgeRatio_near_steps {i : Fin (n+1)} (hi : edgeAngle hβ i ≤ 2*π/3) :
    |sin (edgeAngle hβ (0 : Fin (n+1))/2)/sin (edgeAngle hβ i/2) -
      edgeAngle hβ (0 : Fin (n+1))/edgeAngle hβ i| ≤
      (π/24)*edgeAngle hβ (0 : Fin (n+1))*edgeAngle hβ i ∧
    |edgeAngle hβ (0 : Fin (n+1))/edgeAngle hβ i -
      modelAngle β (0 : Fin (n+1))/modelAngle β i| ≤
      |1/4-β^2| / shiftedSize β (n+1)^2 ∧
    |sqrt (edgeResolventSpectrum hβ (n+1) i.val / edgeResolventSpectrum hβ (n+1) 0)
        - 1/(2*(i.val:ℝ)+1)| ≤
      (π/24)*edgeAngle hβ (0 : Fin (n+1))*edgeAngle hβ i +
        |1/4-β^2| / shiftedSize β (n+1)^2 := by
  let a := edgeAngle hβ (0 : Fin (n+1))
  let b := edgeAngle hβ i
  let a₀ := modelAngle β (0 : Fin (n+1))
  let b₀ := modelAngle β i
  let r := shiftedSize β (n+1)
  let C := |(1/4:ℝ)-β^2|/(2*r^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h₀ : 0 < a := (edgeAngle_properties hβ (0:Fin (n+1))).1.1
  have ha : a ≤ b := (edgeAngle_strictMono hβ (n+1)).monotone (Fin.zero_le i)
  have hb : 0 < b := h₀.trans_le ha
  have ha₀ : 0 < a₀ := modelAngle_pos n hβ _
  have hb₀ : 0 < b₀ := modelAngle_pos n hβ _
  have hRatio : 0 ≤ a₀/b₀ ∧ a₀/b₀ ≤ 1 := by
    rw [modelAngle_ratio hβ n i]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hA : |a-a₀| ≤ C*a := edgeAngle_near_error hβ n _ (ha.trans hi)
  have hB : |b-b₀| ≤ C*b := edgeAngle_near_error hβ n i hi
  have hp : |a/b-a₀/b₀| ≤ 2*C := by
    have he : a/b-a₀/b₀ = (a-a₀)/b + (a₀/b₀)*((b₀-b)/b) := by
      field_simp [hb.ne', hb₀.ne']
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos hb, abs_mul, abs_of_nonneg hRatio.1,
      abs_div, abs_of_pos hb, abs_sub_comm b₀ b, two_mul]
    apply add_le_add
    · apply (div_le_iff₀ hb).mpr
      exact hA.trans (mul_le_mul_of_nonneg_left ha hC)
    · apply le_trans (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hb.le) hRatio.2)
      exact (div_le_iff₀ hb).mpr hB
  have hs : |sin (a/2)/sin (b/2)-a/b| ≤ (π/24)*a*b := by
    have h := sin_ratio_remainder (show 0 < a/2 by positivity)
      (show a/2 ≤ b/2 by linarith) (show b/2 ≤ π/2 by
        linarith [(edgeAngle_properties hβ i).1.2])
    rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)] at h
    convert h using 1
    ring
  have hp' : |a/b-a₀/b₀| ≤ |1/4-β^2| / shiftedSize β (n+1)^2 :=
    hp.trans_eq (by dsimp only [C,r]; ring)
  refine ⟨hs,hp',?_⟩
  rw [edgeResolvent_sqrt_ratio hβ n i, ← modelAngle_ratio hβ n i]
  change |sin (a/2)/sin (b/2)-a₀/b₀| ≤ (π/24)*a*b + _
  calc
    _ = |(sin (a/2)/sin (b/2)-a/b) + (a/b-a₀/b₀)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hs (hp.trans_eq (by
      dsimp only [C,r]
      ring)))

theorem edgeRatio_near {i : Fin (n+1)} (hi : edgeAngle hβ i ≤ 2*π/3) :
    |sqrt (edgeResolventSpectrum hβ (n+1) i.val / edgeResolventSpectrum hβ (n+1) 0)
        - 1/(2*(i.val:ℝ)+1)| ≤
      (π/24)*edgeAngle hβ (0 : Fin (n+1))*edgeAngle hβ i +
        |1/4-β^2| / shiftedSize β (n+1)^2 := by
  exact (edgeRatio_near_steps hβ n hi).2.2

end
end PersymmetricExtremals
