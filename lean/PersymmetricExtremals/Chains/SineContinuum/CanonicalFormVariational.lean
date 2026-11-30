import PersymmetricExtremals.Chains.SineContinuum.CanonicalFormDerivative
import PersymmetricExtremals.Chains.StringMeasure.BridgeRayleigh

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set MeasureTheory StringMeasure InnerProductSpace
open scoped InnerProductSpace ENNReal
noncomputable section

private theorem canonicalShift_quadratic (φ : BridgeL2 canonicalBridgeMeasure) :
    ⟪φ,bridgeShift canonicalBridgeMeasure (1/4) φ⟫_ℝ =
      ‖φ‖^2+(1/4)*⟪φ,bridgeIntegralOperator canonicalBridgeMeasure φ⟫_ℝ := by
  change ⟪φ,φ+(1/4:ℝ) • bridgeIntegralOperator canonicalBridgeMeasure φ⟫_ℝ=_
  rw [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right]

private theorem canonicalShift_quadratic_pos {φ : BridgeL2 canonicalBridgeMeasure} (hφ : φ≠0) :
    0<⟪φ,bridgeShift canonicalBridgeMeasure (1/4) φ⟫_ℝ := by
  rw [canonicalShift_quadratic]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.2 hφ))
    (mul_nonneg (by norm_num) ((bridgeIntegralOperator_positive canonicalBridgeMeasure).inner_nonneg_right _))

private theorem canonicalShift_slope_norm (f : ℝ → ℝ) (hf : CanonicalQuadraticDomain f) :
    ‖canonicalWeightedSlope f hf‖^2 =
      ∫ p, (spatialWeight p*deriv f p)^2 ∂unitMeasure := by
  have h := canonicalWeightedSlope_coeFn f hf
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,
    ← canonicalBridgeMeasure_integral (fun p => (spatialWeight p*deriv f p)^2)]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Splitting off the constant mode leaves the shifted canonical cut energy. -/
theorem canonicalQuadratic_split_mean (f : ℝ → ℝ) (hf : CanonicalQuadraticDomain f) :
    canonicalQuadratic f =
      ⟪canonicalWeightedSlope f hf,bridgeShift canonicalBridgeMeasure (1/4)
        (canonicalWeightedSlope f hf)⟫_ℝ + (1/4)*(∫ p, f p ∂unitMeasure)^2 := by
  have h₁ : Integrable (fun p => (spatialWeight p*deriv f p)^2) unitMeasure := by
    refine (hf.weightedDerivative.integrable_mul hf.weightedDerivative).congr
      (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply, pow_two]
  have h₂ : Integrable (fun p => (f p)^2) unitMeasure := by
    refine (hf.function.integrable_mul hf.function).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply, pow_two]
  unfold canonicalQuadratic
  change (∫ p, spatialWeight p^2*(deriv f p)^2+(1/4)*(f p)^2 ∂unitMeasure)=_
  simp_rw [← mul_pow]
  rw [integral_add h₁ (h₂.const_mul (1/4:ℝ)),integral_const_mul,
    canonicalShift_quadratic,canonicalShift_slope_norm,(canonicalWeightedSlope_pairings f hf).2]
  ring

/-- The quarter-diagonal factor with an attained supremum in the
printed local-AC weighted form domain. -/
theorem canonicalForm_greatest_eval (p : UnitPoint) :
    IsGreatest ((fun f : ℝ → ℝ => f p ^ 2/canonicalQuadratic f) ''
      {f | CanonicalQuadraticDomain f}) (4*bridgeDiagonal canonicalBridgeMeasure (1/4) p) := by
  let u := bridgeCut canonicalBridgeMeasure p
  let V := bridgeInverse canonicalBridgeMeasure (1/4) u
  let A := bridgeShift canonicalBridgeMeasure (1/4)
  let a := ⟪u,V⟫_ℝ
  have hu : u≠0 := bridgeCut_ne_zero canonicalBridgeMeasure p
  have hA : A V=u := bridgeShift_inverse_apply canonicalBridgeMeasure (by norm_num) u
  have hV : V≠0 := fun hv => hu (by rw [← hA,hv,map_zero])
  have hVQ : ⟪V,A V⟫_ℝ=a := by rw [hA,real_inner_comm]
  have ha : 0<a := hVQ ▸ canonicalShift_quadratic_pos hV
  have hDiag : 4*bridgeDiagonal canonicalBridgeMeasure (1/4) p=4+a := by
    change 4*(1+(1/4:ℝ)*a)=4+a
    ring
  have hRay := bridgeRayleigh_greatest canonicalBridgeMeasure (by norm_num : (0:ℝ)≤1/4) hu
  constructor
  · obtain ⟨g,hg,hSlope,hMean⟩ := canonicalWeightedSlope_surjective_centered V
    let f := fun q => g q+4
    obtain ⟨hf,hfSlope⟩ := canonicalWeightedSlope_add_const hg 4
    have hfSlope' : canonicalWeightedSlope f hf=V := hfSlope.trans hSlope
    have hfMean : (∫ q, f q ∂unitMeasure)=4 := by
      have hgI : Integrable g unitMeasure := hg.function.integrable (by norm_num)
      show (∫ q, g q+4 ∂unitMeasure)=4
      rw [integral_add hgI (integrable_const (4:ℝ)),
        hMean,integral_const,probReal_univ,one_smul,zero_add]
    have hfEval := (canonicalWeightedSlope_pairings f hf).1 p
    rw [hfSlope',hfMean] at hfEval
    change a=f p-4 at hfEval
    have hfQ := canonicalQuadratic_split_mean f hf
    rw [hfSlope',hfMean,hVQ] at hfQ
    have hfp : f p=4+a := by linarith only [hfEval]
    have hfQ' : canonicalQuadratic f=4+a := by linarith only [hfQ]
    refine ⟨f,hf,?_⟩
    change f p ^ 2/canonicalQuadratic f=_
    rw [hfp,hfQ',hDiag,pow_two,mul_div_cancel_right₀ _ (by positivity : 4+a≠0)]
  · rintro q ⟨f,hf,rfl⟩
    change CanonicalQuadraticDomain f at hf
    change f p ^ 2/canonicalQuadratic f≤_
    let φ := canonicalWeightedSlope f hf
    let c := ∫ q, f q ∂unitMeasure
    let b := ⟪u,φ⟫_ℝ
    let R := ⟪φ,A φ⟫_ℝ
    have hQ : canonicalQuadratic f=R+c^2/4 := by
      rw [canonicalQuadratic_split_mean f hf]
      change R+(1/4)*c^2=R+c^2/4
      ring
    have hP : f p=b+c := by
      have hb : b=f p-c := (canonicalWeightedSlope_pairings f hf).1 p
      linarith only [hb]
    have hR : 0≤R := by
      by_cases hφ : φ=0
      · simp [R,hφ]
      · exact (canonicalShift_quadratic_pos hφ).le
    have hB : b^2≤a*R := by
      by_cases hφ : φ=0
      · simp [b,R,hφ]
      have he : b^2/R≤a := hRay.2 ⟨φ,hφ,rfl⟩
      exact (div_le_iff₀ (canonicalShift_quadratic_pos hφ)).1 he
    have hRsum : 0≤R+c^2/4 := by positivity
    rw [hP,hQ,hDiag]
    rcases hRsum.eq_or_lt with hz|hp
    · rw [← hz,div_zero]
      positivity
    apply (div_le_iff₀ hp).2
    have h₁ := mul_nonneg (by positivity : 0≤(4+a)/a) (sub_nonneg.mpr hB)
    have h₂ := div_nonneg (sq_nonneg (a*c-4*b)) (by positivity : 0≤4*a)
    have hId : (4+a)*(R+c^2/4)-(b+c)^2 =
        (4+a)/a*(a*R-b^2)+(a*c-4*b)^2/(4*a) := by
      field_simp [ha.ne']
      ring
    have hsum := add_nonneg h₁ h₂
    rw [← hId] at hsum
    simpa only [mul_comm (4+a) (R+c^2/4)] using sub_nonneg.mp hsum

theorem canonicalForm_diagonal_supremum (p : UnitPoint) :
    bridgeDiagonal canonicalBridgeMeasure (1/4) p = (1/4:ℝ)*
      sSup ((fun f : ℝ → ℝ => f p ^ 2/canonicalQuadratic f) '' {f | CanonicalQuadraticDomain f}) := by
  rw [(canonicalForm_greatest_eval p).csSup_eq]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
