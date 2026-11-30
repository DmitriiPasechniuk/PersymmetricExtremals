import PersymmetricExtremals.Chains.SineContinuum.FerrersBiorthogonalityAlgebra
import PersymmetricExtremals.Chains.SineContinuum.LegendreNorm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Continuous extensions of the endpoint products in the real-angle proof. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter Polynomial MeasureTheory
open scoped Topology Interval

private def weightedAngleLog (θ : ℝ) : ℝ :=
  sqrt (1-cos θ)*(sqrt (1+cos θ)*log (sqrt (1+cos θ))) -
    sqrt (1+cos θ)*(sqrt (1-cos θ)*log (sqrt (1-cos θ)))

private theorem weightedAngleLog_continuous : Continuous weightedAngleLog := by
  have ha : Continuous fun θ : ℝ => sqrt (1-cos θ) := by fun_prop
  have hb : Continuous fun θ : ℝ => sqrt (1+cos θ) := by fun_prop
  exact (ha.mul (continuous_mul_log.comp hb)).sub (hb.mul (continuous_mul_log.comp ha))

private theorem angle_cos_cut {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : cos θ ∈ Ioo (-1:ℝ) 1 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  constructor <;> nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_pos hs]

private theorem weightedAngleLog_interior {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    weightedAngleLog θ = sin θ*((1/2)*log ((1+cos θ)/(1-cos θ))) := by
  have hc := angle_cos_cut hθ
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hminus : 0 < 1-cos θ := sub_pos.mpr hc.2
  have hplus : 0 < 1+cos θ := by linarith [hc.1]
  have hroot : sqrt (1-cos θ)*sqrt (1+cos θ) = sin θ := by
    rw [← sqrt_mul hminus.le, show (1-cos θ)*(1+cos θ)=sin θ^2 by
      nlinarith [sin_sq_add_cos_sq θ], sqrt_sq hs.le]
  unfold weightedAngleLog
  rw [log_sqrt hminus.le, log_sqrt hplus.le, log_div hplus.ne' hminus.ne', ← hroot]
  ring

private def angleEval (p : Polynomial ℝ) (θ : ℝ) : ℝ := p.eval (cos θ)

private theorem angleEval_continuous (p : Polynomial ℝ) : Continuous (angleEval p) :=
  p.continuous.comp continuous_cos

private def weightedFerrers (n : ℕ) (θ : ℝ) : ℝ :=
  weightedAngleLog θ*angleEval (legendrePolynomial n) θ -
    sin θ*angleEval (legendreLogRemainder n) θ

private theorem weightedFerrers_continuous (n : ℕ) : Continuous (weightedFerrers n) :=
  (weightedAngleLog_continuous.mul (angleEval_continuous _)).sub
    (continuous_sin.mul (angleEval_continuous _))

private theorem weightedFerrers_interior (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    weightedFerrers n θ = sin θ*ferrersLegendreQ n (cos θ) := by
  rw [weightedFerrers, weightedAngleLog_interior hθ, ferrersLegendreQ]
  simp only [angleEval, legendrePolynomial_eval]
  ring

private theorem polynomialFirst_eval (n : ℕ) (x : ℝ) :
    (legendrePolynomial n).derivative.eval x = legendre₁ n x := by
  have h := (legendrePolynomial n).hasDerivAt x
  rw [show (legendrePolynomial n).eval = legendre n from funext (legendrePolynomial_eval n)] at h
  exact h.unique (legendre_derivative n x)

private theorem ferrersQ_deriv_formula (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    deriv (ferrersLegendreQ n) x =
      (legendrePolynomial n).derivative.eval x*((1/2)*log ((1+x)/(1-x))) +
      (legendrePolynomial n).eval x*(1/(1-x^2)) -
      (legendreLogRemainder n).derivative.eval x :=
  (ferrersLegendreQ_hasDerivAt n hx).deriv

theorem ferrersFirstAngle_sq_formula (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ferrersFirstAngle n θ^2 = sin θ*legendre n (cos θ)^2 := by
  change (sqrt (sin θ)*legendre n (cos θ))^2 = _
  rw [mul_pow, sq_sqrt (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]

private theorem ferrersPair_formula (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ferrersFirstAngle n θ*ferrersSecondAngle n θ =
      sin θ*legendre n (cos θ)*ferrersLegendreQ n (cos θ) := by
  change (sqrt (sin θ)*legendre n (cos θ))*(sqrt (sin θ)*ferrersLegendreQ n (cos θ)) = _
  calc
    _ = sqrt (sin θ)^2*legendre n (cos θ)*ferrersLegendreQ n (cos θ) := by ring
    _ = _ := by rw [sq_sqrt (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]

theorem ferrersAngle_pair_continuousOn (n : ℕ) :
    ContinuousOn (fun θ => ferrersFirstAngle n θ*ferrersSecondAngle n θ) (Icc 0 π) := by
  have h : Continuous (fun θ => angleEval (legendrePolynomial n) θ*weightedFerrers n θ) :=
    (angleEval_continuous _).mul (weightedFerrers_continuous _)
  refine h.continuousOn.congr ?_
  intro θ hθ
  change ferrersFirstAngle n θ*ferrersSecondAngle n θ =
    angleEval (legendrePolynomial n) θ*weightedFerrers n θ
  by_cases h0 : θ=0
  · subst θ
    rw [ferrersPair_formula n hθ]
    simp [weightedFerrers, weightedAngleLog]
  by_cases hπ : θ=π
  · subst θ
    rw [ferrersPair_formula n hθ]
    simp [weightedFerrers, weightedAngleLog]
  have hm : θ ∈ Ioo 0 π := ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), lt_of_le_of_ne hθ.2 hπ⟩
  rw [ferrersPair_formula n hθ, weightedFerrers_interior n hm, angleEval, legendrePolynomial_eval]
  ring

theorem ferrersAngle_first_sq_hasDerivAt (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun t => ferrersFirstAngle n t^2)
      (cos θ*legendre n (cos θ)^2-2*sin θ^2*legendre n (cos θ)*legendre₁ n (cos θ)) θ := by
  have h := (hasDerivAt_sin θ).mul
    (((legendre_derivative n (cos θ)).comp θ (hasDerivAt_cos θ)).pow 2)
  have H : ∀ᶠ t in 𝓝 θ, t ∈ Ioo 0 π := Ioo_mem_nhds hθ.1 hθ.2
  have E := H.mono (fun _ ht => ferrersFirstAngle_sq_formula n (Ioo_subset_Icc_self ht))
  apply (h.congr_of_eventuallyEq E).congr_deriv
  simp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem ferrersAngle_pair_hasDerivAt (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    let p := legendre n (cos θ)
    let q := ferrersLegendreQ n (cos θ)
    HasDerivAt (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t)
      (cos θ*p*q-sin θ^2*(legendre₁ n (cos θ)*q+p*deriv (ferrersLegendreQ n) (cos θ))) θ := by
  have hF := (ferrersLegendreQ_hasDerivAt n (angle_cos_cut hθ)).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_sin θ).mul ((legendre_derivative n (cos θ)).comp θ (hasDerivAt_cos θ))).mul
    (hF.comp θ (hasDerivAt_cos θ))
  have H : ∀ᶠ t in 𝓝 θ, t ∈ Ioo 0 π := Ioo_mem_nhds hθ.1 hθ.2
  have E := H.mono (fun _ ht => ferrersPair_formula n (Ioo_subset_Icc_self ht))
  apply (h.congr_of_eventuallyEq E).congr_deriv
  simp only [Function.comp_apply, Pi.mul_apply]
  ring

private def weightedPairDerivative (n : ℕ) (θ : ℝ) : ℝ :=
  let p := angleEval (legendrePolynomial n) θ
  let p₁ := angleEval (legendrePolynomial n).derivative θ
  let w₁ := angleEval (legendreLogRemainder n).derivative θ
  cos θ*p*weightedFerrers n θ -
    sin θ^2*(p₁*weightedFerrers n θ+p*(p₁*weightedAngleLog θ-sin θ*w₁)) -
    sin θ*p^2

private theorem weightedPairDerivative_continuous (n : ℕ) :
    Continuous (weightedPairDerivative n) := by
  have hf : Continuous (weightedFerrers n) := weightedFerrers_continuous n
  have hg := weightedAngleLog_continuous
  have hp := angleEval_continuous (legendrePolynomial n)
  have hp₁ := angleEval_continuous (legendrePolynomial n).derivative
  have hw₁ := angleEval_continuous (legendreLogRemainder n).derivative
  unfold weightedPairDerivative
  fun_prop

private theorem weightedPairDerivative_interior (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    sin θ*deriv (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) θ =
      weightedPairDerivative n θ := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [(ferrersAngle_pair_hasDerivAt n hθ).deriv, ferrersQ_deriv_formula n (angle_cos_cut hθ),
    show 1-cos θ^2=sin θ^2 by linarith [sin_sq_add_cos_sq θ] ]
  simp only [weightedPairDerivative, angleEval, legendrePolynomial_eval, polynomialFirst_eval,
    weightedFerrers_interior n hθ, weightedAngleLog_interior hθ]
  field_simp [hs.ne']
  ring

theorem ferrersWeightedPair_integrable (k n : ℕ) :
    IntervalIntegrable (fun θ => ferrersFirstAngle k θ^2 *
      deriv (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) θ) volume 0 π := by
  let f (θ : ℝ) := (angleEval (legendrePolynomial k) θ)^2*weightedPairDerivative n θ
  have hf : IntervalIntegrable f volume 0 π :=
    (((angleEval_continuous _).pow 2).mul (weightedPairDerivative_continuous n))
      |>.intervalIntegrable _ _
  apply hf.congr_uIoo
  rw [uIoo_of_le pi_pos.le]
  intro θ hm
  change f θ = ferrersFirstAngle k θ^2 *
    deriv (fun t => ferrersFirstAngle n t*ferrersSecondAngle n t) θ
  dsimp only [f]
  rw [ferrersFirstAngle_sq_formula k (Ioo_subset_Icc_self hm), ← weightedPairDerivative_interior n hm]
  simp only [angleEval, legendrePolynomial_eval]
  ring

theorem ferrersWeightedPair_other_integrable (k n : ℕ) :
    IntervalIntegrable (fun θ => deriv (fun t => ferrersFirstAngle k t^2) θ *
      (ferrersFirstAngle n θ*ferrersSecondAngle n θ)) volume 0 π := by
  let g (θ : ℝ) := cos θ*(angleEval (legendrePolynomial k) θ)^2 -
    2*sin θ^2*(angleEval (legendrePolynomial k) θ)*(angleEval (legendrePolynomial k).derivative θ)
  have hpol : Continuous (angleEval (legendrePolynomial k)) := angleEval_continuous _
  have hpol₁ : Continuous (angleEval (legendrePolynomial k).derivative) := angleEval_continuous _
  have hC : Continuous g := by unfold g; fun_prop
  have h := (hC.intervalIntegrable (μ:=volume) 0 π).mul_continuousOn (by
    rw [uIcc_of_le pi_pos.le]
    exact ferrersAngle_pair_continuousOn n)
  apply h.congr_uIoo
  rw [uIoo_of_le pi_pos.le]
  intro θ hθ
  change g θ*(ferrersFirstAngle n θ*ferrersSecondAngle n θ) =
    deriv (fun t => ferrersFirstAngle k t^2) θ*(ferrersFirstAngle n θ*ferrersSecondAngle n θ)
  rw [(ferrersAngle_first_sq_hasDerivAt k hθ).deriv]
  simp only [g,angleEval,legendrePolynomial_eval,polynomialFirst_eval]

theorem ferrersAngle_first_sq_integral (n : ℕ) :
    (∫ θ in (0:ℝ)..π, ferrersFirstAngle n θ^2) = 2/(2*(n:ℝ)+1) := by
  let g (θ : ℝ) := (1-cos θ)/2
  let f (x : ℝ) := (shifted n).eval x^2
  have hC : Continuous g := by unfold g; fun_prop
  have hMono : StrictMonoOn g (Icc 0 π) := by
    intro a ha b hb hab
    have h := strictAntiOn_cos ha hb hab
    unfold g
    linarith
  have hI : g '' Ioo 0 π = Ioo (0:ℝ) 1 := by
    rw [hC.continuousOn.image_Ioo_of_strictMonoOn pi_pos.le hMono]
    simp [g]
  have hg (θ : ℝ) (_ : θ ∈ Ioo 0 π) :
      HasDerivWithinAt g (sin θ/2) (Ioo 0 π) θ := by
    have h := ((hasDerivAt_const θ (1:ℝ)).sub (hasDerivAt_cos θ)).div_const 2
    have hh : HasDerivAt g _ θ := h
    simp only [sub_neg_eq_add,zero_add] at hh
    exact hh.hasDerivWithinAt
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hg
    ((hMono.mono Ioo_subset_Icc_self).monotoneOn) f
  rw [hI] at h
  have he (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : (sin θ/2) • f (g θ) =
      (1/2)*ferrersFirstAngle n θ^2 := by
    rw [ferrersFirstAngle_sq_formula n (Ioo_subset_Icc_self hθ)]
    change (sin θ/2)*legendre n (cos θ)^2=(1/2)*(sin θ*legendre n (cos θ)^2)
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he,integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le pi_pos.le] at h
  have hN : (∫ x in (0:ℝ)..1, f x) = 1/(2*(n:ℝ)+1) := by
    have hNorm := legendre_norm n
    change (∫ x in (0:ℝ)..1, ((shifted n)*(shifted n)).eval x) = _ at hNorm
    simpa only [eval_mul,pow_two,f] using hNorm
  rw [hN] at h
  simp only [div_eq_mul_inv,one_mul] at h ⊢
  linarith

private theorem angleBracket_pullback {f g : ℝ → ℝ} {θ : ℝ} {f' g' : ℝ}
    (hθ : θ ∈ Ioo 0 π) (hf : HasDerivAt f f' (cos θ)) (hg : HasDerivAt g g' (cos θ)) :
    angleBracket (legendreAnglePullback f) (legendreAnglePullback g) θ =
      -(sin θ)^2*(f (cos θ)*g'-f'*g (cos θ)) := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hRoot := (hasDerivAt_sin θ).sqrt hs.ne'
  have hfA : HasDerivAt (legendreAnglePullback f) _ θ :=
    hRoot.mul (hf.comp θ (hasDerivAt_cos θ))
  have hgA : HasDerivAt (legendreAnglePullback g) _ θ :=
    hRoot.mul (hg.comp θ (hasDerivAt_cos θ))
  unfold angleBracket
  rw [hfA.deriv,hgA.deriv]
  change (sqrt (sin θ)*f (cos θ)) *
      ((cos θ/(2*sqrt (sin θ)))*g (cos θ)+sqrt (sin θ)*(g'*(-sin θ))) -
    ((cos θ/(2*sqrt (sin θ)))*f (cos θ)+sqrt (sin θ)*(f'*(-sin θ))) *
      (sqrt (sin θ)*g (cos θ)) = _
  calc
    _ = -(sqrt (sin θ)^2*sin θ)*(f (cos θ)*g'-f'*g (cos θ)) := by ring
    _ = _ := by rw [sq_sqrt hs.le]; ring

private def anglePolynomialBracket (p q : Polynomial ℝ) (θ : ℝ) : ℝ :=
  angleEval (p*q.derivative-p.derivative*q) θ

private theorem anglePolynomialBracket_continuous (p q : Polynomial ℝ) :
    Continuous (anglePolynomialBracket p q) := angleEval_continuous _

private def angleBracketFirstExtension (k n : ℕ) (θ : ℝ) : ℝ :=
  -(sin θ)^2*anglePolynomialBracket (legendrePolynomial k) (legendrePolynomial n) θ

private def angleBracketSecondExtension (k n : ℕ) (θ : ℝ) : ℝ :=
  -(sin θ*weightedAngleLog θ)*anglePolynomialBracket (legendrePolynomial k) (legendrePolynomial n) θ -
    angleEval (legendrePolynomial k) θ*angleEval (legendrePolynomial n) θ +
    sin θ^2*anglePolynomialBracket (legendrePolynomial k) (legendreLogRemainder n) θ

private theorem angleBracketFirstExtension_eq (k n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    angleBracketFirstExtension k n θ =
      angleBracket (ferrersFirstAngle k) (ferrersFirstAngle n) θ := by
  rw [ferrersFirstAngle,ferrersFirstAngle,angleBracket_pullback hθ
    (legendre_derivative k _) (legendre_derivative n _)]
  simp [angleBracketFirstExtension,anglePolynomialBracket,angleEval,legendrePolynomial_eval,
    polynomialFirst_eval]

private theorem angleBracketSecondExtension_eq (k n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    angleBracketSecondExtension k n θ =
      angleBracket (ferrersFirstAngle k) (ferrersSecondAngle n) θ := by
  have hx := angle_cos_cut hθ
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [ferrersFirstAngle,ferrersSecondAngle,angleBracket_pullback hθ (legendre_derivative k _)
    (ferrersLegendreQ_hasDerivAt n hx).differentiableAt.hasDerivAt,
    ferrersQ_deriv_formula n hx]
  unfold angleBracketSecondExtension
  rw [weightedAngleLog_interior hθ]
  simp only [anglePolynomialBracket,angleEval,eval_sub,eval_mul,
    legendrePolynomial_eval,polynomialFirst_eval,ferrersLegendreQ]
  rw [show 1-cos θ^2=sin θ^2 by linarith [sin_sq_add_cos_sq θ] ]
  field_simp [hs.ne']
  ring

def ferrersAngleBracketExtension (k n : ℕ) (θ : ℝ) : ℝ :=
  angleBracketFirstExtension k n θ*angleBracketSecondExtension k n θ

/-- On the open angular interval the continuous extension is the Wronskian product. -/
theorem ferrersAngleBracketExtension_eq (k n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ferrersAngleBracketExtension k n θ =
      angleBracket (ferrersFirstAngle k) (ferrersFirstAngle n) θ *
        angleBracket (ferrersFirstAngle k) (ferrersSecondAngle n) θ := by
  unfold ferrersAngleBracketExtension
  rw [angleBracketFirstExtension_eq k n hθ,angleBracketSecondExtension_eq k n hθ]

theorem ferrersAngleBracketExtension_continuous (k n : ℕ) :
    Continuous (ferrersAngleBracketExtension k n) := by
  unfold ferrersAngleBracketExtension angleBracketFirstExtension angleBracketSecondExtension
  have hPP := anglePolynomialBracket_continuous (legendrePolynomial k) (legendrePolynomial n)
  have hPQ := anglePolynomialBracket_continuous (legendrePolynomial k) (legendreLogRemainder n)
  have hP := angleEval_continuous (legendrePolynomial k)
  have hQ := angleEval_continuous (legendrePolynomial n)
  have hW := weightedAngleLog_continuous
  fun_prop

theorem ferrersAngleBracketExtension_zero (k n : ℕ) : ferrersAngleBracketExtension k n 0 = 0 := by
  simp [ferrersAngleBracketExtension,angleBracketFirstExtension]

theorem ferrersAngleBracketExtension_pi (k n : ℕ) : ferrersAngleBracketExtension k n π = 0 := by
  simp [ferrersAngleBracketExtension,angleBracketFirstExtension]

theorem ferrersAngleBracketExtension_hasDerivAt (k n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    let y := ferrersFirstAngle k
    let p := ferrersFirstAngle n
    let q := ferrersSecondAngle n
    let A := ((k:ℝ)+1/2)^2 - ((n:ℝ)+1/2)^2
    HasDerivAt (ferrersAngleBracketExtension k n)
      (A*(y θ^2*deriv (fun t => p t*q t) θ - deriv (fun t => y t^2) θ*p θ*q θ)) θ := by
  apply (ferrersAngleBracket_product_deriv k n hθ).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
  unfold ferrersAngleBracketExtension
  rw [angleBracketFirstExtension_eq k n ht,angleBracketSecondExtension_eq k n ht]

end

end PersymmetricExtremals.Chains.SineContinuum
