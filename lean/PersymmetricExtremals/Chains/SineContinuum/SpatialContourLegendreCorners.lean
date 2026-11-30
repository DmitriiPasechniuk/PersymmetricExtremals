import PersymmetricExtremals.Chains.SineContinuum.SpatialContourLegendreDerivative
import Mathlib.Analysis.Asymptotics.Lemmas

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter Asymptotics Polynomial
open scoped Topology
noncomputable section

theorem spatialContour_sine_half_norm_bounds :
    ∀ᶠ θ in 𝓝 (0:ℂ), ‖θ‖/4≤‖Complex.sin (θ/2)‖ ∧ ‖Complex.sin (θ/2)‖≤‖θ‖ := by
  have hMap : Tendsto (fun θ : ℂ => θ/2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (2:ℂ)).continuousAt.tendsto (x:=0)
  have h := (Complex.isEquivalent_sin.isLittleO.comp_tendsto hMap).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [h] with θ hθ
  change ‖Complex.sin (θ/2)-θ/2‖≤(1/2:ℝ)*‖θ/2‖ at hθ
  have hL := norm_sub_norm_le (θ/2) (Complex.sin (θ/2))
  rw [norm_sub_rev] at hL
  have hR := norm_sub_norm_le (Complex.sin (θ/2)) (θ/2)
  have hN : ‖θ/2‖=‖θ‖/2 := by rw [norm_div,Complex.norm_two]
  rw [hN] at hθ hL hR
  constructor <;> linarith only [hθ,hL,hR,norm_nonneg θ]

theorem spatialContour_cosine_half_norm_bounds :
    ∀ᶠ θ in 𝓝 (0:ℂ), (1/2:ℝ)≤‖Complex.cos (θ/2)‖ ∧ ‖Complex.cos (θ/2)‖≤2 := by
  have hc : Continuous (fun θ : ℂ => ‖Complex.cos (θ/2)‖) :=
    (Complex.continuous_cos.comp (continuous_id.div_const 2)).norm
  have h : ∀ᶠ θ in 𝓝 (0:ℂ), ‖Complex.cos (θ/2)‖∈Ioo (1/2:ℝ) 2 :=
    hc.continuousAt.eventually_mem (by simpa using (Ioo_mem_nhds
      (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)<2)))
  exact h.mono fun _ hθ => ⟨hθ.1.le,hθ.2.le⟩

theorem spatialContour_cosine_half_parameter (θ : ℂ) :
    (1-Complex.cos θ)/2=Complex.sin (θ/2)^2 := by
  conv_lhs => rw [show θ=2*(θ/2) by ring,Complex.cos_two_mul_eq_one_sub]
  ring

/-- The elliptic parameter vanishes quadratically at the left corner. -/
theorem spatialContour_parameter_corner_zero :
    ∀ᶠ θ in 𝓝 (0:ℂ), ‖θ‖^2/16≤‖(1-Complex.cos θ)/2‖ ∧
      ‖(1-Complex.cos θ)/2‖≤‖θ‖^2 := by
  filter_upwards [spatialContour_sine_half_norm_bounds] with θ hθ
  rw [spatialContour_cosine_half_parameter,norm_pow]
  have hL := pow_le_pow_left₀ (by positivity : 0≤‖θ‖/4) hθ.1 2
  have hR := pow_le_pow_left₀ (norm_nonneg _) hθ.2 2
  exact ⟨by nlinarith only [hL],hR⟩

private theorem log_ratio_near_zero :
    ∀ᶠ θ in 𝓝 (0:ℂ), θ≠0 →
      |Real.log ‖spatialContourNeumannRatio θ‖|≤
        2*|Real.log ‖θ‖|+2*(Real.log 2+Real.log 4) := by
  filter_upwards [spatialContour_sine_half_norm_bounds,spatialContour_cosine_half_norm_bounds] with θ hs hc hθ
  let s := ‖Complex.sin (θ/2)‖
  let c := ‖Complex.cos (θ/2)‖
  let r := ‖θ‖
  have hr : 0<r := norm_pos_iff.mpr hθ
  have hs₀ : 0<s := (by positivity : 0<r/4).trans_le hs.1
  have hc₀ : 0<c := (by norm_num : (0:ℝ)<1/2).trans_le hc.1
  have hRu : ‖spatialContourNeumannRatio θ‖=c^2/s^2 := by
    have h₁ : Complex.cos θ+1=2*Complex.cos (θ/2)^2 := by
      conv_lhs => rw [show θ=2*(θ/2) by ring,Complex.cos_two_mul]
      ring
    have h₂ : Complex.cos θ-1= -2*Complex.sin (θ/2)^2 := by
      conv_lhs => rw [show θ=2*(θ/2) by ring,Complex.cos_two_mul_eq_one_sub]
      ring
    unfold spatialContourNeumannRatio
    rw [h₁,h₂,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_neg,Complex.norm_two]
    change (2*c^2)/(2*s^2)=c^2/s^2
    ring
  have Hsmall : (1/4:ℝ)≤s/r := by
    apply (le_div_iff₀ hr).2
    nlinarith only [show r/4≤s from hs.1]
  have Hbig : s/r≤1 := (div_le_iff₀ hr).2 (by simpa only [one_mul] using hs.2)
  have hLog_le : Real.log (s/r)≤0 := Real.log_nonpos (by positivity) Hbig
  have hLog_ge : -Real.log 4≤Real.log (s/r) := by
    rw [← Real.log_inv,← one_div]
    exact Real.log_le_log (by norm_num) Hsmall
  have hS : |Real.log s|≤|Real.log r|+Real.log 4 := by
    have hL : Real.log s=Real.log r+Real.log (s/r) := by
      rw [Real.log_div hs₀.ne' hr.ne']
      ring
    have hD : |Real.log (s/r)|≤Real.log 4 := by
      rw [abs_of_nonpos hLog_le]
      linarith only [hLog_ge]
    rw [hL]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hD)
  have hC : |Real.log c|≤Real.log 2 := by
    rw [abs_le]
    constructor
    · rw [← Real.log_inv,← one_div]
      exact Real.log_le_log (by norm_num) hc.1
    · exact Real.log_le_log hc₀ hc.2
  rw [hRu,Real.log_div (pow_ne_zero _ hc₀.ne') (pow_ne_zero _ hs₀.ne'),Real.log_pow,Real.log_pow]
  push_cast
  calc
    |2*Real.log c-2*Real.log s|≤|2*Real.log c|+|2*Real.log s| := abs_sub _ _
    _ ≤ _ := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith only [hC,hS]

private theorem log_ratio_near_pi :
    ∀ᶠ θ in 𝓝 (Real.pi:ℂ), θ≠(Real.pi:ℂ) →
      |Real.log ‖spatialContourNeumannRatio θ‖|≤
        2*|Real.log ‖θ-(Real.pi:ℂ)‖|+2*(Real.log 2+Real.log 4) := by
  have hMap : Tendsto (fun θ : ℂ => θ-(Real.pi:ℂ)) (𝓝 (Real.pi:ℂ)) (𝓝 0) := by
    have hc : Continuous (fun θ : ℂ => θ-(Real.pi:ℂ)) := continuous_id.sub continuous_const
    simpa only [sub_self] using (hc.continuousAt (x:=(Real.pi:ℂ))).tendsto
  filter_upwards [hMap.eventually log_ratio_near_zero] with θ H hθ
  have he : spatialContourNeumannRatio (θ-(Real.pi:ℂ))=(spatialContourNeumannRatio θ)⁻¹ := by
    unfold spatialContourNeumannRatio
    rw [Complex.cos_sub_pi,
      show -Complex.cos θ+1= -(Complex.cos θ-1) by ring,
      show -Complex.cos θ-1= -(Complex.cos θ+1) by ring,neg_div_neg_eq,inv_div]
  apply (le_of_eq ?_).trans (H (sub_ne_zero.mpr hθ))
  rw [he,norm_inv,Real.log_inv,abs_neg]

private theorem neumannLog_corner_of_log_ratio (a : ℂ)
    (ha : ∀ θ∈spatialContourClosedStrip, θ≠a)
    (hA : ∀ᶠ θ in 𝓝 a, θ≠a →
      |Real.log ‖spatialContourNeumannRatio θ‖|≤
        2*|Real.log ‖θ-a‖|+2*(Real.log 2+Real.log 4)) :
    spatialContourNeumannLog =O[𝓝[spatialContourClosedStrip] a]
      (fun θ => 1+|Real.log ‖θ-a‖|) := by
  let B := 2+2*(Real.log 2+Real.log 4)+Real.pi
  have Bpos : 2≤B := by
    unfold B
    linarith only [Real.pi_pos,Real.log_nonneg (by norm_num : (1:ℝ)≤2),
      Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  refine IsBigO.of_bound B ?_
  filter_upwards [hA.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with θ hv hθ
  have he := hv (ha θ hθ)
  rw [spatialContourNeumannLog_eq_log hθ]
  have hC : ‖Complex.log (spatialContourNeumannRatio θ)‖≤
      |Real.log ‖spatialContourNeumannRatio θ‖|+Real.pi := by
    unfold Complex.log
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add le_rfl (abs_le.mpr
      ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩)
  calc
    _ ≤ _ := hC
    _ ≤ 2*|Real.log ‖θ-a‖|+2*(Real.log 2+Real.log 4)+Real.pi := by linarith only [he]
    _ ≤ B*‖1+|Real.log ‖θ-a‖|‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr Bpos) (abs_nonneg (Real.log ‖θ-a‖)),
        show B=2+2*(Real.log 2+Real.log 4)+Real.pi from rfl]

private theorem contour_corner_derivative_bound (n : ℕ) (a : ℂ)
    (hL : spatialContourNeumannLog =O[𝓝[spatialContourClosedStrip] a]
      (fun θ => 1+|Real.log ‖θ-a‖|)) :
    spatialContourZDerivative n =O[𝓝[spatialContourClosedStrip] a]
      (fun θ => (1+|Real.log ‖θ-a‖|)^2) := by
  let l := 𝓝[spatialContourClosedStrip] a
  let G (θ : ℂ) : ℝ := 1+|Real.log ‖θ-a‖|
  have hOn : (fun _ : ℂ => (1:ℝ)) =O[l] G :=
    isBigO_of_le l fun θ => by
      rw [norm_one,Real.norm_of_nonneg (by unfold G; positivity)]
      unfold G
      linarith only [abs_nonneg (Real.log ‖θ-a‖)]
  have hcont {f : ℂ → ℂ} (hf : Continuous f) : f =O[l] (fun _ : ℂ => (1:ℝ)) :=
    ((hf.continuousAt (x:=a)).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one (F:=ℝ)
  let P (θ : ℂ) := complexLegendre n (Complex.cos θ)
  let U (θ : ℂ) := ((legendrePolynomial n).map Complex.ofRealHom).derivative.eval (Complex.cos θ)
  let R (θ : ℂ) := ((legendreLogRemainder n).map Complex.ofRealHom).eval (Complex.cos θ)
  let V (θ : ℂ) := ((legendreLogRemainder n).map Complex.ofRealHom).derivative.eval (Complex.cos θ)
  have hP : P =O[l] (fun _ : ℂ => (1:ℝ)) := hcont (by unfold P complexLegendre; fun_prop)
  have hU : U =O[l] (fun _ : ℂ => (1:ℝ)) := hcont (by unfold U; fun_prop)
  have hR : R =O[l] G := (hcont (f:=R) (by unfold R; fun_prop)).trans hOn
  have hV : V =O[l] G := (hcont (f:=V) (by unfold V; fun_prop)).trans hOn
  have hPL : (fun θ => (1/2:ℂ)*P θ*spatialContourNeumannLog θ) =O[l] G := by
    simpa only [Pi.mul_apply,one_mul] using (hP.const_mul_left (1/2:ℂ)).mul hL
  have hUL : (fun θ => (1/2:ℂ)*U θ*spatialContourNeumannLog θ) =O[l] G := by
    simpa only [Pi.mul_apply,one_mul] using (hU.const_mul_left (1/2:ℂ)).mul hL
  have hQ : spatialContourQ n =O[l] G := hPL.sub hR
  have hT : (fun θ => (1/2:ℂ)*U θ*spatialContourNeumannLog θ-V θ) =O[l] G := hUL.sub hV
  have hS : (fun θ => Complex.sin θ^2) =O[l] (fun _ : ℂ => (1:ℝ)) :=
    hcont (Complex.continuous_sin.pow 2)
  have hInterior : (fun θ => Complex.sin θ^2*((1/2:ℂ)*U θ*spatialContourNeumannLog θ-V θ)+P θ)
      =O[l] G := by
    have h : (fun θ => Complex.sin θ^2*((1/2:ℂ)*U θ*spatialContourNeumannLog θ-V θ))
        =O[l] G := by
      simpa only [Pi.mul_apply,one_mul] using hS.mul hT
    exact h.add (hP.trans hOn)
  have hC : Complex.cos =O[l] (fun _ : ℂ => (1:ℝ)) := hcont Complex.continuous_cos
  have hLeading : (fun θ => Complex.cos θ*spatialContourQ n θ^2) =O[l] (fun θ => G θ^2) := by
    simpa only [Pi.mul_apply,one_mul] using hC.mul (hQ.pow 2)
  have hLower : (fun θ => 2*spatialContourQ n θ*
      (Complex.sin θ^2*((1/2:ℂ)*U θ*spatialContourNeumannLog θ-V θ)+P θ)) =O[l] (fun θ => G θ^2) := by
    simpa only [Pi.mul_apply,pow_two] using (hQ.const_mul_left 2).mul hInterior
  exact (hLeading.sub hLower).congr' ((show ∀ᶠ θ in l, θ∈spatialContourClosedStrip from
    self_mem_nhdsWithin).mono fun _ hθ => (spatialContourZDerivative_logarithmic n hθ).symm) EventuallyEq.rfl

theorem spatialContourZDerivative_corner_zero (n : ℕ) :
    spatialContourZDerivative n =O[𝓝[spatialContourClosedStrip] (0:ℂ)]
      (fun θ => (1+|Real.log ‖θ‖|)^2) := by
  have hL := neumannLog_corner_of_log_ratio (0:ℂ) (fun _ hθ => hθ.2.2.1)
    (by simpa only [sub_zero] using log_ratio_near_zero)
  simpa only [sub_zero] using contour_corner_derivative_bound n 0 hL

theorem spatialContourZDerivative_corner_pi (n : ℕ) :
    spatialContourZDerivative n =O[𝓝[spatialContourClosedStrip] (Real.pi:ℂ)]
      (fun θ => (1+|Real.log ‖θ-(Real.pi:ℂ)‖|)^2) :=
  contour_corner_derivative_bound n Real.pi (neumannLog_corner_of_log_ratio Real.pi
    (fun _ hθ => hθ.2.2.2) log_ratio_near_pi)

end
end PersymmetricExtremals.Chains.SineContinuum
