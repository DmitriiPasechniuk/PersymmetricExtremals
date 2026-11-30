import PersymmetricExtremals.Chains.StringMeasure.StringCDFRegularity
import PersymmetricExtremals.Chains.StringMeasure.ProbabilityGreenPrimitive

namespace PersymmetricExtremals.Chains.StringMeasure

open Continuum GroundState MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Interval Topology Asymptotics

noncomputable section

private theorem hasDerivAt_comp_zero_of_lipschitzOn {a F : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzOnWith L a (Icc 0 1)) (hF : ∀ x, F x ∈ Icc 0 1)
    {x : ℝ} (hD : HasDerivAt F 0 x) : HasDerivAt (a ∘ F) 0 x := by
  have hbig : (fun y => a (F y)-a (F x)) =O[𝓝 x] (fun y => F y-F x) :=
    Asymptotics.IsBigO.of_bound (L:ℝ) (Eventually.of_forall fun y => by
      simpa only [Real.dist_eq,Real.norm_eq_abs] using hL.dist_le_mul _ (hF y) _ (hF x))
  have hlittle : (fun y => F y-F x) =o[𝓝 x] (fun y => y-x) := by
    simpa only [smul_zero,sub_zero] using hD.isLittleO
  apply HasDerivAt.of_isLittleO
  simpa only [smul_zero,sub_zero,Function.comp_apply] using hbig.trans_isLittleO hlittle

private theorem primitive_derivative_inside_ae {a g : ℝ → ℝ}
    (hg : Integrable g unitMeasure)
    (ha : ∀ p ∈ Icc (0:ℝ) 1, a p = ∫ s in Iic p, g s ∂unitMeasure) :
    ∀ᵐ p ∂unitMeasure, HasDerivAt a (g p) p := by
  let G := (Ioo (0:ℝ) 1).indicator g
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioo).2 hg
  have hz : (∫ s in Iic (0:ℝ), G s) = 0 := by
    rw [show (∫ s in Iic (0:ℝ), G s) =
      ∫ s in Iic (0:ℝ) ∩ Ioo (0:ℝ) 1, g s by
      rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,inter_comm] ]
    have he : Iic (0:ℝ) ∩ Ioo 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_empty_iff_false,iff_false]
      exact fun h => h.2.1.not_ge h.1
    simp [he]
  have hA (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : a p = ∫ s in (0:ℝ)..p, G s := by
    have he := intervalIntegral.integral_Iio_sub_Iio' (a := (0:ℝ)) (b := p)
      hG.integrableOn hG.integrableOn
    rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio,hz,sub_zero] at he
    rw [ha p hp,← he]
    change (∫ s in Iic p, g s ∂volume.restrict (Ioo (0:ℝ) 1)) = _
    unfold G
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Iic,inter_comm]
  have hAC : unitMeasure ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [hAC.ae_le (LocallyIntegrable.ae_hasDerivAt_integral hG.locallyIntegrable),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with p hpD hp
  have he : a =ᶠ[𝓝 p] fun q => ∫ s in (0:ℝ)..q, G s := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq using hA q (Ioo_subset_Icc_self hq)
  simpa only [G,indicator_of_mem hp] using (hpD 0).congr_of_eventuallyEq he

variable (m : PackingDensity) (hm : 0 < ∫ x, m.value x) (hc : HasCompactSupport m.value)

/-- Reconstruct the bounded free-string mode from the Dirichlet Green
equation in probability coordinates, even when the quantile has jumps. -/
theorem probabilityGreen_freeString {a : ℝ → ℝ} (haM : Measurable a)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (τ : ℝ)
    (haI : Integrable a (quantileMeasure (stringMeasure m hm hc)))
    (hG : ∀ p ∈ Icc (0:ℝ) 1, a p =
      τ*∫ t, (min p t-p*t)*a t ∂quantileMeasure (stringMeasure m hm hc)) :
    ∃ f : ℝ → ℝ, FreeStringMode m hm hc τ f ∧
      ∀ p ∈ Icc (0:ℝ) 1, stringQuantilePrimitive m hm hc f p = a p := by
  let μ := stringMeasure m hm hc
  let ν := quantileMeasure μ
  let ρ := stringDensity m hm hc
  let F := (cdf μ : ℝ → ℝ)
  let Y := stringQuantile m hm hc
  let C := τ * ∫ t, (1-t)*a t ∂ν
  let B := a ∘ F
  let f (y : ℝ) := C - τ * ∫ x in Iic y, B x
  let := stringQuantileMeasure_finite m hm hc
  have hν : ∀ᵐ p ∂ν, p ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hF (y : ℝ) : F y ∈ Icc (0:ℝ) 1 := ⟨cdf_nonneg μ y,cdf_le_one μ y⟩
  have hFC : Continuous F := cdf_continuous
  obtain ⟨L,hL⟩ := probabilityGreen_lipschitz ν hν haI τ hG
  have hBC : Continuous B := hL.continuousOn.comp_continuous hFC hF
  have hBcomp : HasCompactSupport B := by
    obtain ⟨x,y,hx,hy⟩ := stringCDF_saturated m hm hc
    refine (isCompact_Icc (a := x) (b := y)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => ?_) isClosed_Icc)
    change a (F z) ≠ 0 at hz
    refine ⟨le_of_not_gt fun h => hz ?_,le_of_not_gt fun h => hz ?_⟩
    · have h0 : F z = 0 := le_antisymm ((monotone_cdf μ h.le).trans_eq hx) (hF z).1
      rw [h0,ha0]
    · have h1 : F z = 1 := le_antisymm (hF z).2 (hy.symm.trans_le (monotone_cdf μ h.le))
      rw [h1,ha1]
  have hBI : Integrable B := hBC.integrable_of_hasCompactSupport hBcomp
  have hP (y : ℝ) : (∫ x in Iic y, B x) =
      (∫ x in Iic (0:ℝ), B x)+(∫ x in (0:ℝ)..y, B x) := by
    have h := intervalIntegral.integral_Iio_sub_Iio' (a := (0:ℝ)) (b := y)
      hBI.integrableOn hBI.integrableOn
    rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio] at h
    linarith only [h]
  have hfD (y : ℝ) : HasDerivAt f (-τ*B y) y := by
    rw [show f = (fun z => C-τ*((∫ x in Iic (0:ℝ), B x)+(∫ x in (0:ℝ)..z, B x))) by
      funext z
      exact congrArg (fun k => C-τ*k) (hP z)]
    have h := intervalIntegral.integral_hasDerivAt_right (hBI.intervalIntegrable (a := 0) (b := y))
      hBC.stronglyMeasurable.stronglyMeasurableAtFilter hBC.continuousAt
    exact (h.const_add _ |>.const_mul τ |>.const_sub C).congr_deriv (by ring)
  have hfBd : Bornology.IsBounded (range f) := by
    refine (Metric.isBounded_iff_subset_closedBall (0:ℝ)).2 ⟨|C| + |τ| * (∫ x, ‖B x‖),?_⟩
    rintro _ ⟨y,rfl⟩
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    unfold f
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    simp only [abs_neg,abs_mul]
    apply add_le_add_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_indicator measurableSet_Iic]
    exact integral_mono_ae (hBI.norm.indicator measurableSet_Iic) hBI.norm
      (Eventually.of_forall fun x => (indicator_le_self' fun _ _ => norm_nonneg (B _)) x)
  have hfY (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
      f (Y p) = C-τ*∫ t in Iio p, a t ∂ν := by
    unfold f
    rw [quantileMeasure_integral_below hp haM ha0]
    rfl
  have he (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : a p =
      ∫ s in Iic p, f (Y s) ∂unitMeasure := by
    rw [probabilityGreen_primitive ν hν haI τ hG p hp]
    apply integral_congr_ae
    have hfull : ∀ᵐ q ∂unitMeasure, q ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [(Measure.restrict_le_self (μ := unitMeasure) (s := Iic p)).absolutelyContinuous.ae_le hfull]
      with q hq
    exact (hfY q hq).symm
  have hfDiff : Differentiable ℝ f := fun y => (hfD y).differentiableAt
  have hdA := primitive_derivative_inside_ae
    (string_pulledBack_integrable m hm hc hfDiff.continuous hfBd) he
  have hAC (x y : ℝ) : AbsolutelyContinuousOnInterval (deriv f) x y := by
    rw [show deriv f = fun z => -τ*B z from funext fun z => (hfD z).deriv]
    exact (hL.comp_absolutelyContinuousOnInterval (fun y _ => hF y)
      (stringCDF_locallyAC m hm hc x y)).const_mul _
  have hAμ : ∀ᵐ y ∂μ, HasDerivAt a (f y) (F y) := by
    have h' : ∀ᵐ p ∂μ.map F, HasDerivAt a (f (Y p)) p := by
      rw [show μ.map F = unitMeasure from cdf_map_unitMeasure μ]
      exact hdA
    filter_upwards [ae_of_ae_map hFC.measurable.aemeasurable h',
      stringQuantile_cdf_ae m hm hc] with y hy hy'
    change Y (F y) = y at hy'
    rwa [hy'] at hy
  have hA : ∀ᵐ y : ℝ, 0 < ρ y → HasDerivAt a (f y) (F y) := by
    have hdM : Measurable (fun y => ENNReal.ofReal (ρ y)) :=
      (stringDensity_measurable m hm hc).ennreal_ofReal
    change ∀ᵐ y ∂volume.withDensity (fun y => ENNReal.ofReal (ρ y)),
      HasDerivAt a (f y) (F y) at hAμ
    filter_upwards [(ae_withDensity_iff hdM).1 hAμ] with y hy hρ
    exact hy (ENNReal.ofReal_pos.mpr hρ).ne'
  have hEq : ∀ᵐ y : ℝ, HasDerivAt (deriv f) (-τ*ρ y*f y) y := by
    filter_upwards [hA,stringCDF_hasDerivAt_ae m hm hc] with y hy hDy
    change HasDerivAt F (ρ y) y at hDy
    have hBd : HasDerivAt B (f y * ρ y) y := by
      rcases eq_or_lt_of_le (stringDensity_nonneg m hm hc y) with hz | hz
      · have hr : ρ y = 0 := hz.symm
        rw [hr,mul_zero]
        exact hasDerivAt_comp_zero_of_lipschitzOn hL hF (hr ▸ hDy)
      · exact (hy hz).comp y hDy
    rw [show deriv f = fun z => -τ*B z from funext fun z => (hfD z).deriv]
    exact (hBd.const_mul (-τ)).congr_deriv (by ring)
  exact ⟨f,⟨hfDiff,hAC,hEq,hfBd⟩,fun p hp => (he p hp).symm⟩

end
end PersymmetricExtremals.Chains.StringMeasure
