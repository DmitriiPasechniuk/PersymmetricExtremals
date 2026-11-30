import PersymmetricExtremals.Chains.SineContinuum.ThetaIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set
open scoped Interval

noncomputable section

/-- The two real integrands of the Legendre period between branch points.
The complementary period is taken after removing its factor of (i). -/
def legendreCurveIntegrand (p x : ℝ) : ℝ := 1/sqrt (x*(1-x)*(1-p*x))

def legendreComplementIntegrand (p x : ℝ) : ℝ := 1/sqrt (x*(x-1)*(1-p*x))

private theorem sineSquare_open_image :
    (fun θ : ℝ => sin θ^2) '' Ioo (0:ℝ) (π/2) = Ioo (0:ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos])
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
    exact ⟨sq_pos_of_pos hs,by nlinarith [sin_sq_add_cos_sq θ,sq_pos_of_pos hc]⟩
  · intro hy
    have hs : 0 < sqrt y := sqrt_pos.2 hy.1
    have hsq : (sqrt y)^2=y := sq_sqrt hy.1.le
    have hlt : sqrt y < 1 := by
      nlinarith [hy.2,mul_nonneg (show 0 ≤ sqrt y by positivity) (show 0 ≤ sqrt y by positivity)]
    refine ⟨arcsin (sqrt y),⟨arcsin_pos.mpr hs,arcsin_lt_pi_div_two.mpr hlt⟩,?_⟩
    change sin (arcsin (sqrt y))^2=y
    rw [sin_arcsin (by linarith) hlt.le,hsq]

private theorem sineSquare_injOn :
    InjOn (fun θ : ℝ => sin θ^2) (Ioo (0:ℝ) (π/2)) := by
  have hm : StrictMonoOn (fun θ : ℝ => sin θ^2) (Ioo (0:ℝ) (π/2)) := by
    intro x hx y hy hxy
    have hx' : x∈Icc (-(π/2)) (π/2) := ⟨by linarith [hx.1,pi_pos],hx.2.le⟩
    have hy' : y∈Icc (-(π/2)) (π/2) := ⟨by linarith [hy.1,pi_pos],hy.2.le⟩
    exact pow_lt_pow_left₀ (strictMonoOn_sin hx' hy' hxy)
      (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])).le (by decide : (2:ℕ)≠0)
  exact hm.injOn

theorem legendreCurve_first_period {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫ x in Ioo (0:ℝ) 1, legendreCurveIntegrand p x) = π*hypergeometricF p := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f:=fun θ : ℝ => sin θ^2) (f':=fun θ : ℝ => 2*sin θ*cos θ)
    measurableSet_Ioo (fun θ _ => by
      have hh := (hasDerivAt_sin θ).pow 2
      exact (hh.congr_deriv (by ring)).hasDerivWithinAt)
    sineSquare_injOn (legendreCurveIntegrand p)
  rw [sineSquare_open_image] at h
  rw [h,← show (2:ℝ)*Chains.SineJacobi.ellipticK p = π*hypergeometricF p by
    rw [ellipticK_parameter_eq_F hp.le hp']; ring]
  rw [Chains.SineJacobi.ellipticK,intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
  have hq : 0 < 1-p*sin θ^2 := by
    have hsle : sin θ^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
    have hl := mul_le_of_le_one_right hp.le hsle
    linarith
  have hrad : sin θ^2*(1-sin θ^2)*(1-p*sin θ^2) =
      (sin θ*cos θ)^2*(1-p*sin θ^2) := by
    rw [show 1-sin θ^2=cos θ^2 by linarith [sin_sq_add_cos_sq θ] ]
    ring
  change |2*sin θ*cos θ| * legendreCurveIntegrand p (sin θ^2) = 2*(1/sqrt (1-p*sin θ^2))
  rw [legendreCurveIntegrand,hrad,sqrt_mul (sq_nonneg _),
    sqrt_sq (mul_nonneg hs.le hc.le),abs_of_nonneg (by positivity)]
  field_simp [hs.ne',hc.ne',(sqrt_pos.2 hq).ne']

private def legendreComplementMap (p t : ℝ) : ℝ := 1/(1-(1-p)*t)

private theorem legendreComplementDenominator {p t : ℝ}
    (_hp : 0<p) (hp' : p<1) (ht : t∈Ioo (0:ℝ) 1) :
    p < 1-(1-p)*t ∧ 1-(1-p)*t < 1 := by
  exact ⟨by nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr ht.2)],
    by nlinarith [mul_pos (sub_pos.mpr hp') ht.1]⟩

private theorem legendreComplementMap_image {p : ℝ} (hp : 0<p) (hp' : p<1) :
    legendreComplementMap p '' Ioo (0:ℝ) 1 = Ioo (1:ℝ) (1/p) := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h := legendreComplementDenominator hp hp' ht
    have hd := hp.trans h.1
    change 1 < 1/(1-(1-p)*t) ∧ 1/(1-(1-p)*t)<1/p
    exact ⟨by simpa only [one_div_one] using one_div_lt_one_div_of_lt hd h.2,
      one_div_lt_one_div_of_lt hp h.1⟩
  · intro hx
    have hx₀ : 0 < x := zero_lt_one.trans hx.1
    let t := (1-1/x)/(1-p)
    have ha : 1/x < 1 := by simpa only [one_div_one] using one_div_lt_one_div_of_lt zero_lt_one hx.1
    have hb : p < 1/x := by
      simpa only [one_div_div,div_one] using one_div_lt_one_div_of_lt hx₀ hx.2
    have hD : 0<1-p := sub_pos.mpr hp'
    have ht : t∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr ha) hD,
      (div_lt_one hD).mpr (by linarith)⟩
    refine ⟨t,ht,?_⟩
    have hd : 1-(1-p)*t=1/x := by dsimp only [t]; field_simp; ring
    rw [legendreComplementMap,hd,one_div_div,div_one]

private theorem legendreComplementMap_injOn {p : ℝ} (hp : 0<p) (hp' : p<1) :
    InjOn (legendreComplementMap p) (Ioo (0:ℝ) 1) := by
  apply StrictMonoOn.injOn
  intro x hx y hy hxy
  have hy' := hp.trans (legendreComplementDenominator hp hp' hy).1
  have hD : 1-(1-p)*y < 1-(1-p)*x := by
    nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr hxy)]
  exact one_div_lt_one_div_of_lt hy' hD

theorem legendreCurve_second_period {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫ x in Ioo (1:ℝ) (1/p), legendreComplementIntegrand p x) =
      π*hypergeometricF (1-p) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f:=legendreComplementMap p) (f':=fun t => (1-p)/(1-(1-p)*t)^2)
    measurableSet_Ioo (fun t ht => by
      have hd := hp.trans (legendreComplementDenominator hp hp' ht).1
      have hf : HasDerivAt (fun x : ℝ => 1-(1-p)*x) (-(1-p)) t := by
        convert ((hasDerivAt_id t).const_mul (1-p)).const_sub 1 using 1
        · ext x; rfl
        · ring
      have h₁ : HasDerivAt (legendreComplementMap p) ((1-p)/(1-(1-p)*t)^2) t := by
        have hi := hf.inv hd.ne'
        simp only [neg_neg] at hi
        convert hi using 1
        funext x
        exact one_div _
      exact h₁.hasDerivWithinAt)
    (legendreComplementMap_injOn hp hp') (legendreComplementIntegrand p)
  rw [legendreComplementMap_image hp hp'] at h
  rw [h,← legendreCurve_first_period (sub_pos.mpr hp') (by linarith)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  let d := 1-(1-p)*t
  have hd : 0<d := hp.trans (legendreComplementDenominator hp hp' ht).1
  have h1 : 0<1-p := sub_pos.mpr hp'
  have hrad : (1/d)*(1/d-1)*(1-p*(1/d)) =
      ((1-p)/d^2)^2*(t*(1-t)*(1-(1-p)*t)) := by
    rw [show 1-(1-p)*t=d from rfl]
    field_simp [hd.ne']
    dsimp [d]
    ring
  have hpqrt : 0 < t*(1-t)*(1-(1-p)*t) :=
    mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) hd
  change |(1-p)/d^2| * (1/sqrt ((1/d)*(1/d-1)*(1-p*(1/d)))) =
    1/sqrt (t*(1-t)*(1-(1-p)*t))
  rw [hrad,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),abs_of_nonneg (by positivity)]
  field_simp [hd.ne',h1.ne',(sqrt_pos.2 hpqrt).ne']

end
end PersymmetricExtremals.Chains.SineContinuum
