import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenEnergy
import PersymmetricExtremals.Chains.SineContinuum.SpatialReferenceResidual
import PersymmetricExtremals.Chains.SineContinuum.LegendreOrthogonality

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open scoped Topology Interval

noncomputable section

/-- The reflected solution `F₂` in §5.2. -/
def spatialNormalF₂ (p : ℝ) : ℝ := hypergeometricF (1-p)

/-- The two branches of the integral operator `M` in §5.2. -/
def spatialNormalModeOperator (x : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv hypergeometricF s ^ 2 * (∫ p in Ioo s 1, x p * (spatialNormalF₂ p)^2) +
  deriv spatialNormalF₂ s ^ 2 * (∫ p in Ioo 0 s, x p * (hypergeometricF p)^2)

theorem spatialNormal_Legendre_parameter (j : ℕ) (p : ℝ) :
    legendreValue j p=legendre j (1-2*p) := by
  unfold legendreValue legendre
  rw [show (1-(1-2*p))/2=p by ring]

theorem spatialNormal_hypergeometric_ge_one {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    1≤hypergeometricF p ∧ 1≤spatialNormalF₂ p := by
  have h (q : ℝ) (hq : q∈Ioo (0:ℝ) 1) : 1≤hypergeometricF q := by
    have hb := (LegendreForm.parameter_value_bounds (Ioo_subset_Ico_self hq)).1
    have hl := log_nonpos (sub_nonneg.mpr hq.2.le) (sub_le_self _ hq.1.le)
    linarith
  exact ⟨h p hp,h (1-p) (reflect_mem hp)⟩

theorem spatialNormalF₁_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt hypergeometricF (regularSolution.firstDerivative p) p :=
  regularSolution.hasDerivAt_value p hp

theorem spatialNormalF₂_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialNormalF₂ (-deriv hypergeometricF (1-p)) p := by
  have h := ((spatialNormalF₁_hasDerivAt (reflect_mem hp)).comp p
    ((hasDerivAt_id p).const_sub 1))
  change HasDerivAt spatialNormalF₂ _ p at h
  rw [← (spatialNormalF₁_hasDerivAt (reflect_mem hp)).deriv,mul_neg_one] at h
  exact h

theorem spatialNormal_wronskian {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialWeight p^2*(deriv hypergeometricF p*spatialNormalF₂ p-
      hypergeometricF p*deriv spatialNormalF₂ p)=1/π := by
  have h := spatialDirichletLeft_wronskian hp
  rw [show spatialWeight p^2=p*(1-p) from sq_sqrt
      (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)), (spatialNormalF₂_hasDerivAt hp).deriv,
    (spatialNormalF₁_hasDerivAt hp).deriv,
    (spatialNormalF₁_hasDerivAt (reflect_mem hp)).deriv]
  unfold spatialNormalF₂ spatialDirichletLeft at *
  rw [sub_sub_cancel] at h
  linear_combination h

private theorem spatialDirichletLeft_eq_spatial_flux {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialDirichletLeft p=spatialWeight p^2*deriv hypergeometricF p := by
  rw [spatialDirichletLeft,(spatialNormalF₁_hasDerivAt hp).deriv,
    show spatialWeight p^2=p*(1-p) from sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]

private theorem spatialDirichletLeft_reflect_eq_spatial_flux {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialDirichletLeft (1-p)=-(spatialWeight p^2*deriv spatialNormalF₂ p) := by
  rw [spatialDirichletLeft_eq_spatial_flux (reflect_mem hp),spatialWeight_reflect,
    (spatialNormalF₂_hasDerivAt hp).deriv,mul_neg,neg_neg]

/-- The two endpoint solutions and their Wronskian in the variables of §5.2. -/
theorem spatialNormal_green_endpoint_solutions :
    let y₁ (p : ℝ) := spatialWeight p^2*deriv hypergeometricF p
    let y₂ (p : ℝ) := spatialWeight p^2*deriv spatialNormalF₂ p
    Tendsto y₁ (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Tendsto y₂ (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    ∀ p∈Ioo (0:ℝ) 1,
      HasDerivAt (deriv y₁) (y₁ p/(4*spatialWeight p^2)) p ∧
      HasDerivAt (deriv y₂) (y₂ p/(4*spatialWeight p^2)) p ∧
      y₁ p*deriv y₂ p-deriv y₁ p*y₂ p=1/(4*π) := by
  dsimp only
  have hA := spatialDirichletLeft_continuousAt (p := 0) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · have h := hA.continuousWithinAt (s := Ioi (0:ℝ))
    rw [ContinuousWithinAt,spatialDirichletLeft_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    exact spatialDirichletLeft_eq_spatial_flux hp
  · have h : ContinuousAt (fun p : ℝ => -spatialDirichletLeft (1-p)) 1 := by
      have hAt : ContinuousAt spatialDirichletLeft (1-(1:ℝ)) := by simpa only [sub_self] using hA
      exact (hAt.comp (f := fun p : ℝ => 1-p) (x := (1:ℝ))
        (continuousAt_const.sub continuousAt_id)).neg
    have h' := h.continuousWithinAt (s := Iio (1:ℝ))
    rw [ContinuousWithinAt,sub_self,spatialDirichletLeft_zero,neg_zero] at h'
    refine h'.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with p hp
    rw [spatialDirichletLeft_reflect_eq_spatial_flux hp,neg_neg]
  · intro p hp
    have hD {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
        HasDerivAt (fun q => spatialWeight q^2*deriv hypergeometricF q) (hypergeometricF t/4) t ∧
        HasDerivAt (fun q => spatialWeight q^2*deriv spatialNormalF₂ q) (spatialNormalF₂ t/4) t :=
      spatialHypergeometric_divergence ht
    have hw : spatialWeight p≠0 := (bridgeWeight_pos hp).ne'
    refine ⟨?_,?_,?_⟩
    · have h := (((spatialNormalF₁_hasDerivAt hp).div_const 4).congr_deriv
        (show regularSolution.firstDerivative p/4 =
          spatialWeight p^2*deriv hypergeometricF p/(4*spatialWeight p^2) by
          rw [← (spatialNormalF₁_hasDerivAt hp).deriv]
          field_simp [hw])).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun _ hq => (hD hq).1.deriv)
      exact h
    · have h := (((spatialNormalF₂_hasDerivAt hp).div_const 4).congr_deriv
        (show -deriv hypergeometricF (1-p)/4 =
          spatialWeight p^2*deriv spatialNormalF₂ p/(4*spatialWeight p^2) by
          rw [← (spatialNormalF₂_hasDerivAt hp).deriv]
          field_simp [hw])).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun _ hq => (hD hq).2.deriv)
      exact h
    · rw [(hD hp).1.deriv,(hD hp).2.deriv]
      have hW := spatialNormal_wronskian hp
      rw [show (1:ℝ)/(4*π)=(1/π)/4 by ring]
      linear_combination hW/4

theorem spatialNormal_Green_formula (s p : UnitPoint) :
    spatialDirichletGreen s p = -4*π*spatialWeight s^2*spatialWeight p^2*
      deriv hypergeometricF (min (s:ℝ) p)*deriv spatialNormalF₂ (max (s:ℝ) p) := by
  unfold spatialDirichletGreen
  rcases le_total (s:ℝ) p with h|h
  · rw [min_eq_left h,max_eq_right h,spatialDirichletLeft_eq_spatial_flux s.property,
      spatialDirichletLeft_reflect_eq_spatial_flux p.property]
    ring
  · rw [min_eq_right h,max_eq_left h,spatialDirichletLeft_eq_spatial_flux p.property,
      spatialDirichletLeft_reflect_eq_spatial_flux s.property]
    ring

theorem spatialNormal_residual_left {p s : UnitPoint} (hs : (s:ℝ)<p) :
    bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s =
      π*spatialWeight s*deriv hypergeometricF s*spatialNormalF₂ p := by
  rw [spatialReferenceResidual_eq,spatialCanonicalResidual,spatialWeightedResidual,
    ite_eq_left hs.le,spatialDirichletLeft_eq_spatial_flux s.property]
  unfold spatialNormalF₂
  field_simp [(bridgeWeight_pos s.property).ne']

theorem spatialNormal_residual_right {p s : UnitPoint} (hs : (p:ℝ)<s) :
    bridgeReferenceResidual canonicalBridgeMeasure (1/4) p s =
      π*spatialWeight s*deriv spatialNormalF₂ s*hypergeometricF p := by
  rw [spatialReferenceResidual_eq,spatialCanonicalResidual,spatialWeightedResidual,
    ite_eq_right (not_le.mpr hs),spatialDirichletLeft_reflect_eq_spatial_flux s.property]
  field_simp [(bridgeWeight_pos s.property).ne']

theorem spatialNormal_Z_formula (p : UnitPoint) :
    spatialZ p=π^2/16*spatialWeight p*(hypergeometricF p*spatialNormalF₂ p)^2 := by
  rw [spatialZ,spatialCanonicalDiagonal]
  unfold spatialNormalF₂
  change spatialWeight p*(π/4*hypergeometricF p*hypergeometricF (1-p))^2=_
  ring

/-- The quadratic profile is the integral of the two normal Green branches. -/
theorem spatialNormal_B_formula (s : UnitPoint) :
    spatialQuadraticProfile s=π^2*spatialWeight s^2*spatialNormalModeOperator spatialZOne s := by
  let E (p : ℝ) := spatialZOne p*(deriv (spatialDirichletGreen s) p)^2
  have hs := s.property
  have hE : IntegrableOn E (Ioo 0 1) volume := (spatialGreenEnergy_identity hs).1
  have hL : IntervalIntegrable E volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hE.mono_set (Ioo_subset_Ioo_right hs.2.le)
  have hR : IntervalIntegrable E volume s 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hE.mono_set (Ioo_subset_Ioo_left hs.1.le)
  have hSplit : (∫ p in Ioo (0:ℝ) 1, E p)=
      (∫ p in Ioo (0:ℝ) s, E p)+(∫ p in Ioo (s:ℝ) 1, E p) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hs.1.le,
      intervalIntegral.integral_of_le hs.2.le,integral_Ioc_eq_integral_Ioo] using
        (intervalIntegral.integral_add_adjacent_intervals hL hR).symm
  have hLL : (∫ p in Ioo (0:ℝ) s, E p)=
      π^2*spatialWeight s^4*((deriv spatialNormalF₂ s)^2*(∫ p in Ioo (0:ℝ) s,
        spatialZOne p*(hypergeometricF p)^2)) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    unfold E
    rw [(spatialDirichletGreen_hasDerivAt_left hp hs).deriv,spatialDirichletLeft_reflect_eq_spatial_flux hs]
    ring
  have hRR : (∫ p in Ioo (s:ℝ) 1, E p)=
      π^2*spatialWeight s^4*((deriv hypergeometricF s)^2*(∫ p in Ioo (s:ℝ) 1,
        spatialZOne p*(spatialNormalF₂ p)^2)) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    unfold E spatialNormalF₂
    rw [(spatialDirichletGreen_hasDerivAt_right hp hs).deriv,spatialDirichletLeft_eq_spatial_flux hs]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (bridgeWeight_pos hs).ne')
  rw [spatialQuadraticProfile_eq_green]
  change (∫ p in Ioo (0:ℝ) 1, E p)=_
  rw [hSplit,hLL,hRR]
  unfold spatialNormalModeOperator
  change _=spatialWeight s^2*(π^2*spatialWeight s^2*_)
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
