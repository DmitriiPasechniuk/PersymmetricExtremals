import PersymmetricExtremals.Chains.SineContinuum.SpatialContourPhi
import PersymmetricExtremals.Chains.SineContinuum.ComplexEllipticGrowth
import PersymmetricExtremals.Chains.SineContinuum.SpatialContourLegendreTop
import PersymmetricExtremals.Chains.SineContinuum.SpatialContourLegendreCorners

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter
open scoped Topology ComplexConjugate

noncomputable section

theorem spatialContourParameter_top_norm {θ : ℂ} (hθ : Real.log 32≤θ.im) :
    (Real.exp θ.im/8≤‖spatialContourParameter θ‖ ∧ ‖spatialContourParameter θ‖≤Real.exp θ.im) ∧
    (Real.exp θ.im/8≤‖1-spatialContourParameter θ‖ ∧ ‖1-spatialContourParameter θ‖≤Real.exp θ.im) := by
  have hp : 0≤θ.im := (Real.log_nonneg (by norm_num)).trans hθ
  obtain ⟨_,hUp,hLow⟩ := spatialContour_trigonometric_top_bounds hp
  have he : 32≤Real.exp θ.im := by
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<32)] using Real.exp_le_exp.mpr hθ
  have he₀ : Real.exp (-θ.im)≤1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hp)
  have hQ : 1-spatialContourParameter θ=(1+Complex.cos θ)/2 := by unfold spatialContourParameter; ring
  rw [hQ,spatialContourParameter,norm_div,norm_div,Complex.norm_ofNat]
  have hPos := norm_add_le (1:ℂ) (Complex.cos θ)
  have hNeg := norm_sub_le (1:ℂ) (Complex.cos θ)
  have hlP := norm_sub_norm_le (Complex.cos θ) (-1)
  have hlN := norm_sub_norm_le (Complex.cos θ) 1
  rw [norm_one] at hPos hNeg hlN
  rw [norm_neg,norm_one,sub_neg_eq_add] at hlP
  rw [norm_sub_rev] at hlN
  rw [add_comm] at hlP
  exact ⟨⟨by linarith only [hLow,hlN,he,he₀],by linarith only [hNeg,hUp,he]⟩,
    ⟨by linarith only [hLow,hlP,he,he₀],by linarith only [hPos,hUp,he]⟩⟩

theorem spatialContourSin_top_norm {θ : ℂ} (hθ : Real.log 32≤θ.im) :
    Real.exp θ.im/8≤‖Complex.sin θ‖ ∧ ‖Complex.sin θ‖≤Real.exp θ.im := by
  have hy : 0≤θ.im := (Real.log_nonneg (by norm_num)).trans hθ
  have he : 32≤Real.exp θ.im := by
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<32)] using Real.exp_le_exp.mpr hθ
  have hsmall : Real.exp (-θ.im)≤1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hy)
  let a := Complex.exp (-θ*I)
  let b := Complex.exp (θ*I)
  have ha : ‖a‖=Real.exp θ.im := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hb : ‖b‖=Real.exp (-θ.im) := by rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have h := norm_sub_norm_le a b
  rw [ha,hb] at h
  refine ⟨?_,(spatialContour_trigonometric_top_bounds hy).1⟩
  change _≤‖(a-b)*I/2‖
  rw [norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  linarith only [h,he,hsmall]

theorem spatialContourPhi_top_bound :
    ∃ C>0, ∀ θ : ℂ, Real.log 32≤θ.im →
      ‖spatialContourPhi θ‖≤C*(1+θ.im)^2 := by
  obtain ⟨C,hC,hF⟩ := complexEllipticF_norm_large
  refine ⟨8*C^2,by positivity,?_⟩
  intro θ hθ
  let E := Real.exp θ.im
  let p := spatialContourParameter θ
  let q := 1-p
  have hy : 0≤θ.im := (Real.log_nonneg (by norm_num)).trans hθ
  have hE : 32≤E := by
    simpa only [E,Real.exp_log (by norm_num : (0:ℝ)<32)] using Real.exp_le_exp.mpr hθ
  obtain ⟨⟨hpL,hpU⟩,⟨hqL,hqU⟩⟩ := spatialContourParameter_top_norm hθ
  have hp4 : 4≤‖p‖ := by dsimp [E,p] at *; linarith
  have hq4 : 4≤‖q‖ := by dsimp [E,p,q] at *; linarith
  have hp0 : 0<‖p‖ := (by norm_num : (0:ℝ)<4).trans_le hp4
  have hq0 : 0<‖q‖ := (by norm_num : (0:ℝ)<4).trans_le hq4
  have hlogP : Real.log ‖p‖≤θ.im := by
    simpa only [Real.log_exp] using Real.log_le_log hp0 hpU
  have hlogQ : Real.log ‖q‖≤θ.im := by
    simpa only [Real.log_exp] using Real.log_le_log hq0 hqU
  have hA : ‖complexEllipticFUpper p‖≤C*(1+θ.im)/Real.sqrt ‖p‖ := by
    rw [complexEllipticFUpper,Complex.norm_conj]
    have h := hF (conj p) (by simpa only [Complex.norm_conj] using hp4)
    rw [Complex.norm_conj] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlogP) hC.le) (Real.sqrt_nonneg _))
  have hB : ‖complexEllipticF q‖≤C*(1+θ.im)/Real.sqrt ‖q‖ :=
    (hF q hq4).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlogQ) hC.le) (Real.sqrt_nonneg _))
  have hS : E/8≤Real.sqrt ‖p‖*Real.sqrt ‖q‖ := by
    rw [← Real.mul_self_sqrt (by dsimp [E]; positivity : 0≤E/8)]
    exact mul_le_mul (Real.sqrt_le_sqrt hpL) (Real.sqrt_le_sqrt hqL)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSin : ‖Complex.sin θ‖≤E := (spatialContour_trigonometric_top_bounds hy).1
  calc
    ‖spatialContourPhi θ‖ ≤ E*((C*(1+θ.im)/Real.sqrt ‖p‖)*(C*(1+θ.im)/Real.sqrt ‖q‖)) := by
      simp only [spatialContourPhi,norm_mul]
      rw [mul_assoc]
      exact mul_le_mul hSin (mul_le_mul hA hB (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = (E*(C*(1+θ.im))^2)/(Real.sqrt ‖p‖*Real.sqrt ‖q‖) := by ring
    _ ≤ (E*(C*(1+θ.im))^2)/(E/8) :=
      div_le_div_of_nonneg_left (by positivity) (by dsimp [E]; positivity) hS
    _ = _ := by field_simp [show E≠0 by dsimp [E]; positivity]

private theorem parameter_log_corner {x q : ℝ} (hx : 0<x) (hx₁ : x≤1/2)
    (hqL : x^2/16≤q) (hqU : q≤x^2) :
    1+|Real.log q|≤(3+Real.log 16)*(1+|Real.log x|) := by
  have hQ : 0<q := (by positivity : 0<x^2/16).trans_le hqL
  have hq₁ : q≤1 := hqU.trans (by nlinarith)
  have hL := Real.log_le_log (show 0<x^2/16 by positivity) hqL
  rw [Real.log_div (pow_ne_zero _ hx.ne') (by norm_num),Real.log_pow,Nat.cast_ofNat] at hL
  have hl₀ : 0≤Real.log (16:ℝ) := Real.log_nonneg (by norm_num)
  have hxlog : 0≤-Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.le (hx₁.trans (by norm_num)))
  rw [abs_of_nonpos (Real.log_nonpos hQ.le hq₁),
    abs_of_nonpos (Real.log_nonpos hx.le (hx₁.trans (by norm_num)))]
  nlinarith [mul_nonneg hl₀ hxlog]

theorem spatialContourPhi_corner_zero :
    ∃ C>0, ∀ᶠ θ in 𝓝[spatialContourClosedStrip] (0:ℂ),
      ‖spatialContourPhi θ‖≤C*‖θ‖*(1+|Real.log ‖θ‖|) := by
  obtain ⟨C,hC,hF⟩ := complexEllipticF_norm_near_one
  have hLog₀ : 0≤Real.log (16:ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨8*C*(3+Real.log 16),by positivity,?_⟩
  have hSmall : ∀ᶠ θ : ℂ in 𝓝 (0:ℂ), ‖θ‖≤1/2 := by
    have hNorm : ContinuousAt (fun θ : ℂ => ‖θ‖) (0:ℂ) := continuous_norm.continuousAt
    have hRadius : ‖(0:ℂ)‖ < (1/2:ℝ) := by norm_num
    exact hNorm.eventually_mem (Iic_mem_nhds hRadius)
  filter_upwards [self_mem_nhdsWithin, hSmall.filter_mono nhdsWithin_le_nhds,
    spatialContour_parameter_corner_zero.filter_mono nhdsWithin_le_nhds,
    spatialContour_sine_half_norm_bounds.filter_mono nhdsWithin_le_nhds,
    spatialContour_cosine_half_norm_bounds.filter_mono nhdsWithin_le_nhds] with θ hθ hsmall hpar hs hc
  have hNorm : 0<‖θ‖ := norm_pos_iff.mpr hθ.2.2.1
  have hpL : ‖θ‖^2/16≤‖spatialContourParameter θ‖ := hpar.1
  have hpU : ‖spatialContourParameter θ‖≤‖θ‖^2 := hpar.2
  have hp0 : 0<‖spatialContourParameter θ‖ := (by positivity : 0<‖θ‖^2/16).trans_le hpL
  have hpSmall : ‖spatialContourParameter θ‖≤1/3 := hpU.trans (by nlinarith [norm_nonneg θ])
  have hSin : ‖Complex.sin θ‖≤(4:ℝ)*‖θ‖ := by
    conv_lhs => rw [show θ=2*(θ/2) by ring,Complex.sin_two_mul]
    rw [norm_mul,norm_mul,Complex.norm_two]
    have hm := mul_le_mul hs.2 hc.2 (norm_nonneg _) (norm_nonneg _)
    nlinarith only [hm]
  have h1 : ‖complexEllipticFUpper (spatialContourParameter θ)‖≤2 := by
    rw [complexEllipticFUpper,Complex.norm_conj]
    exact complexEllipticF_norm_near_zero (by rw [Complex.norm_conj]; linarith)
  have h₂ : ‖complexEllipticF (1-spatialContourParameter θ)‖≤
      C*((3+Real.log 16)*(1+|Real.log ‖θ‖|)) := by
    have h := hF (1-spatialContourParameter θ) (by simpa only [sub_sub_cancel] using hp0)
      (by simpa only [sub_sub_cancel] using hpSmall)
    rw [sub_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (parameter_log_corner hNorm hsmall hpL hpU) hC.le)
  unfold spatialContourPhi
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (4*‖θ‖)*2*(C*((3+Real.log 16)*(1+|Real.log ‖θ‖|))) :=
      mul_le_mul (mul_le_mul hSin h1 (norm_nonneg _) (by positivity)) h₂ (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem spatialContourPhi_corner_pi :
    ∃ C>0, ∀ᶠ θ in 𝓝[spatialContourClosedStrip] (Real.pi:ℂ),
      ‖spatialContourPhi θ‖≤C*‖θ-(Real.pi:ℂ)‖*(1+|Real.log ‖θ-(Real.pi:ℂ)‖|) := by
  obtain ⟨C,hC,hF⟩ := spatialContourPhi_corner_zero
  let F (θ : ℂ) := (Real.pi:ℂ)-conj θ
  have hMap : MapsTo F spatialContourClosedStrip spatialContourClosedStrip := by
    intro θ hθ
    have he (z : ℂ) : F (F z)=z := by unfold F; simp
    have hp₀ : F 0=(Real.pi:ℂ) := by simp [F]
    have hpπ : F (Real.pi:ℂ)=0 := by simp [F]
    refine ⟨?_,?_,?_,?_⟩
    · simp only [F,sub_re,ofReal_re,conj_re]
      exact ⟨sub_nonneg.mpr hθ.1.2,sub_le_self _ hθ.1.1⟩
    · simpa [F] using hθ.2.1
    · exact fun h => hθ.2.2.2 (by rw [← he θ,h,hp₀])
    · exact fun h => hθ.2.2.1 (by rw [← he θ,h,hpπ])
  have hc : Continuous F := continuous_const.sub Complex.continuous_conj
  have ht : Tendsto F (𝓝[spatialContourClosedStrip] (Real.pi:ℂ))
      (𝓝[spatialContourClosedStrip] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    have hm : ∀ᶠ θ in 𝓝[spatialContourClosedStrip] (Real.pi:ℂ), θ∈spatialContourClosedStrip :=
      self_mem_nhdsWithin
    refine ⟨?_,hm.mono (fun _ h => hMap h)⟩
    simpa only [F,conj_ofReal,sub_self] using (hc.continuousAt (x:=(Real.pi:ℂ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := spatialContourClosedStrip) (a := (Real.pi:ℂ)))
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually hF] with θ hθ
  have hn : ‖F θ‖=‖θ-(Real.pi:ℂ)‖ := by
    unfold F
    rw [show (Real.pi:ℂ)-conj θ= -(conj (θ-(Real.pi:ℂ))) by simp,
      norm_neg,Complex.norm_conj]
  change ‖spatialContourPhi (F θ)‖≤C*‖F θ‖*(1+|Real.log ‖F θ‖|) at hθ
  rw [show spatialContourPhi (F θ)=conj (spatialContourPhi θ) from spatialContourPhi_reflect θ,
    Complex.norm_conj,hn] at hθ
  exact hθ

end
end PersymmetricExtremals.Chains.SineContinuum
