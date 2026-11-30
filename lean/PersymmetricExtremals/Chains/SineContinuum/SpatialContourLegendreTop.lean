import PersymmetricExtremals.Chains.SineContinuum.SpatialContourLegendreDerivative
import PersymmetricExtremals.Chains.SineContinuum.ComplexLegendreQGrowth

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set
noncomputable section

/-- Exponential comparability of the sine and cosine, uniform in the real coordinate. -/
theorem spatialContour_trigonometric_top_bounds {θ : ℂ} (hθ : 0≤θ.im) :
    ‖Complex.sin θ‖≤Real.exp θ.im ∧ ‖Complex.cos θ‖≤Real.exp θ.im ∧
      (Real.exp θ.im-Real.exp (-θ.im))/2≤‖Complex.cos θ‖ := by
  let a := Complex.exp (-θ*I)
  let b := Complex.exp (θ*I)
  have ha : ‖a‖=Real.exp θ.im := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hb : ‖b‖=Real.exp (-θ.im) := by rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have hθ' : Real.exp (-θ.im)≤Real.exp θ.im := Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < Real.exp θ.im := Real.exp_pos _
  have hs : ‖a-b‖≤‖a‖+‖b‖ := norm_sub_le _ _
  have hc : ‖b+a‖≤‖a‖+‖b‖ := (norm_add_le _ _).trans_eq (add_comm _ _)
  have hl : ‖a‖-‖b‖≤‖b+a‖ := by
    have h := norm_sub_norm_le a (-b)
    simpa only [norm_neg,sub_neg_eq_add,add_comm a b] using h
  rw [ha,hb] at hs hc hl
  refine ⟨?_,?_,?_⟩
  · change ‖(a-b)*I/2‖≤_
    rw [norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
    linarith only [hs,hθ']
  · change ‖(b+a)/2‖≤_
    rw [norm_div,Complex.norm_ofNat]
    linarith only [hc,hθ']
  · change _≤‖(b+a)/2‖
    rw [norm_div,Complex.norm_ofNat]
    linarith only [hl]

private theorem large_im_exp_bounds {θ : ℂ} (hθ : Real.log 16≤θ.im) :
    0≤θ.im ∧ 16≤Real.exp θ.im ∧
      Real.exp θ.im/4≤‖Complex.cos θ‖ := by
  have h0 : 0≤θ.im := (Real.log_nonneg (by norm_num)).trans hθ
  have he : 16≤Real.exp θ.im := by
    have h := Real.exp_le_exp.mpr hθ
    rwa [Real.exp_log (by norm_num : (0:ℝ)<16)] at h
  have h₀ := (spatialContour_trigonometric_top_bounds h0).2.2
  have h₁ : Real.exp (-θ.im)≤1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr h0)
  exact ⟨h0,he,by linarith only [h₀,he,h₁]⟩

private theorem large_cos_mem_cut {θ : ℂ} (hθ : Real.log 16≤θ.im) :
    Complex.cos θ∈legendreCutDomain := by
  rintro ⟨x,hx,h⟩
  obtain ⟨_,h₀,h₁⟩ := large_im_exp_bounds hθ
  rw [← h,Complex.norm_real,Real.norm_eq_abs] at h₁
  have hx' : |x|≤1 := abs_le.mpr hx
  linarith only [h₀,h₁,hx']

theorem spatialContourZDerivative_top_bound (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ θ∈spatialContourClosedStrip, Real.log 16≤θ.im →
      ‖spatialContourZDerivative n θ‖≤C*Real.exp (-((2*(n:ℝ)+1)*θ.im)) := by
  obtain ⟨A,hA,hQ⟩ := complexLegendreQ_norm_bound n
  obtain ⟨B,hB,hQ'⟩ := complexLegendreQ_deriv_norm_bound n
  let a := A*4^(n+1)
  let b := B*4^(n+2)
  have ha : 0<a := by unfold a; positivity
  have hb : 0<b := by unfold b; positivity
  refine ⟨a^2+2*a*b,by positivity,?_⟩
  intro θ hθ h₁
  let E := Real.exp θ.im
  have hE : 0<E := Real.exp_pos _
  obtain ⟨hi,h₀,hL⟩ := large_im_exp_bounds h₁
  obtain ⟨hsUpper,hcUpper,_⟩ := spatialContour_trigonometric_top_bounds hi
  have hQ₀ : ‖complexLegendreQ n (Complex.cos θ)‖ ≤ a/E^(n+1) := by
    calc
      _ ≤ A/‖Complex.cos θ‖^(n+1) := hQ _ (by linarith only [h₀,hL])
      _ ≤ A/(E/4)^(n+1) := div_le_div_of_nonneg_left hA.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hL _)
      _ = _ := by rw [div_pow,div_div_eq_mul_div]
  have hQ₁ : ‖deriv (complexLegendreQ n) (Complex.cos θ)‖ ≤ b/E^(n+2) := by
    calc
      _ ≤ B/‖Complex.cos θ‖^(n+2) := hQ' _ (by linarith only [h₀,hL])
      _ ≤ B/(E/4)^(n+2) := div_le_div_of_nonneg_left hB.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hL _)
      _ = _ := by rw [div_pow,div_div_eq_mul_div]
  rw [spatialContourZDerivative_neumann n hθ (large_cos_mem_cut h₁)]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ E*(a/E^(n+1))^2+2*E^2*(a/E^(n+1))*(b/E^(n+2)) := by
      gcongr
    _ = _ := by
      rw [Real.exp_neg,show (2*(n:ℝ)+1)*θ.im=((2*n+1:ℕ):ℝ)*θ.im by push_cast; ring,Real.exp_nat_mul]
      change E*(a/E^(n+1))^2+2*E^2*(a/E^(n+1))*(b/E^(n+2))=
        (a^2+2*a*b)*(E^(2*n+1))⁻¹
      rw [pow_succ E (2*n),Nat.mul_comm 2 n,pow_mul E n 2]
      simp only [pow_succ]
      field_simp [hE.ne']

end
end PersymmetricExtremals.Chains.SineContinuum
