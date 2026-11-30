import PersymmetricExtremals.Chains.SineContinuum.SpatialDirichletGreen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- The weighted residual, using the left value at the jump at `p`. -/
def spatialWeightedResidual (p s : ℝ) : ℝ :=
  if s ≤ p then π*hypergeometricF (1-p)*spatialDirichletLeft s
  else -π*hypergeometricF p*spatialDirichletLeft (1-s)

private def spatialResidualPrimitive (p s : ℝ) : ℝ :=
  spatialWeightedResidual p s + if s ≤ p then 0 else 1

private def spatialResidualFlux (p s : ℝ) : ℝ :=
  (π/4)*hypergeometricF (min s p)*hypergeometricF (1-max s p)

private def spatialResidualPotential (p s : ℝ) : ℝ :=
  spatialWeightedResidual p s/(4*s*(1-s))

private def spatialResidualFluxDerivative (p s : ℝ) : ℝ :=
  if s < p then (π/4)*hypergeometricF (1-p)*regularSolution.firstDerivative s
  else -(π/4)*hypergeometricF p*regularSolution.firstDerivative (1-s)

private theorem spatialResidualPrimitive_left {p s : ℝ} (hs : s≤p) :
    spatialResidualPrimitive p s = π*hypergeometricF (1-p)*spatialDirichletLeft s := by
  simp [spatialResidualPrimitive,spatialWeightedResidual,hs]

private theorem spatialResidualPrimitives_match {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    π*hypergeometricF (1-p)*spatialDirichletLeft p =
      -π*hypergeometricF p*spatialDirichletLeft (1-p)+1 := by
  have h := spatialDirichletLeft_wronskian hp
  have hπ : π*(1/π)=1 := by field_simp [pi_ne_zero]
  linear_combination π*h + hπ

private theorem spatialResidualPrimitive_right {p s : ℝ} (hp : p∈Ioo (0:ℝ) 1) (hs : p≤s) :
    spatialResidualPrimitive p s = -π*hypergeometricF p*spatialDirichletLeft (1-s)+1 := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [spatialResidualPrimitive_left le_rfl,spatialResidualPrimitives_match hp]
  · simp [spatialResidualPrimitive,spatialWeightedResidual,not_le.mpr hs]

private theorem spatialResidualFlux_left {p s : ℝ} (hs : s≤p) :
    spatialResidualFlux p s = (π/4)*hypergeometricF s*hypergeometricF (1-p) := by
  simp only [spatialResidualFlux,min_eq_left hs,max_eq_right hs]

private theorem spatialResidualFlux_right {p s : ℝ} (hs : p≤s) :
    spatialResidualFlux p s = (π/4)*hypergeometricF p*hypergeometricF (1-s) := by
  simp only [spatialResidualFlux,min_eq_right hs,max_eq_left hs]

private theorem spatialResidualPrimitive_jet {p s : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (hs : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (spatialResidualPrimitive p) (spatialResidualFlux p s) s := by
  have hL := (spatialDirichletLeft_hasDerivAt hs).const_mul (π*hypergeometricF (1-p))
  have hR := ((((spatialDirichletLeft_hasDerivAt (reflect_mem hs)).comp s
    ((hasDerivAt_id s).const_sub 1)).const_mul (-π*hypergeometricF p))).add_const 1
  have left (hle : s≤p) :
      HasDerivWithinAt (spatialResidualPrimitive p) (spatialResidualFlux p s) (Iic p) s := by
    have hd := hL.congr_deriv (show _ = spatialResidualFlux p s by
      rw [spatialResidualFlux_left hle]
      ring)
    exact hd.hasDerivWithinAt.congr (fun _ hx => spatialResidualPrimitive_left hx)
      (spatialResidualPrimitive_left hle)
  have right (hle : p≤s) :
      HasDerivWithinAt (spatialResidualPrimitive p) (spatialResidualFlux p s) (Ici p) s := by
    have hd := hR.congr_deriv (show _ = spatialResidualFlux p s by
      rw [spatialResidualFlux_right hle]
      ring)
    exact hd.hasDerivWithinAt.congr (fun _ hx => spatialResidualPrimitive_right hp hx)
      (spatialResidualPrimitive_right hp hle)
  rcases lt_trichotomy s p with h|rfl|h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · have h := (left le_rfl).union (right le_rfl)
    rw [Iic_union_Ici] at h
    exact h.hasDerivAt (by simp)
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

private theorem spatialResidualFlux_rightJet {p s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) :
    HasDerivWithinAt (spatialResidualFlux p) (spatialResidualFluxDerivative p s) (Ioi s) s := by
  by_cases h : s < p
  · have hD := ((regularSolution.hasDerivAt_value s hs).const_mul (π/4)).mul_const
      (hypergeometricF (1-p))
    refine ((hD.congr_deriv (by rw [spatialResidualFluxDerivative,ite_eq_left h]; ring)).congr_of_eventuallyEq ?_).hasDerivWithinAt
    exact eventually_of_mem (Iio_mem_nhds h) fun t ht => spatialResidualFlux_left ht.le
  · have hle := le_of_not_gt h
    have hD := ((regularSolution.hasDerivAt_value (1-s) (reflect_mem hs)).comp s
      ((hasDerivAt_id s).const_sub 1)).const_mul ((π/4)*hypergeometricF p)
    refine (hD.congr_deriv (by rw [spatialResidualFluxDerivative,ite_eq_right h]; ring)).hasDerivWithinAt.congr ?_
      (spatialResidualFlux_right hle)
    intro t ht
    exact spatialResidualFlux_right (hle.trans ht.le)

private theorem spatialResidualFluxDerivative_eq_potential {p s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hne : s≠p) :
    spatialResidualFluxDerivative p s = spatialResidualPotential p s := by
  have h₀ := hs.1.ne'
  have h₁ := (sub_pos.mpr hs.2).ne'
  rcases lt_or_gt_of_ne hne with h|h
  · rw [spatialResidualFluxDerivative,ite_eq_left h,spatialResidualPotential,spatialWeightedResidual,
      ite_eq_left h.le,spatialDirichletLeft]
    field_simp [h₀,h₁]
  · rw [spatialResidualFluxDerivative,ite_eq_right (not_lt.mpr h.le),spatialResidualPotential,
      spatialWeightedResidual,ite_eq_right (not_le.mpr h),spatialDirichletLeft,sub_sub_cancel]
    field_simp [h₀,h₁]

theorem spatialWeightedResidual_eq_negative_Green_derivative {p s : ℝ}
    (hp : p∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) (hne : s≠p) :
    spatialWeightedResidual p s = -deriv (spatialDirichletGreen s) p := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [(spatialDirichletGreen_hasDerivAt_right ⟨h,hp.2⟩ hs).deriv,
      spatialWeightedResidual,ite_eq_left h.le]
    ring
  · rw [(spatialDirichletGreen_hasDerivAt_left ⟨hp.1,h⟩ hs).deriv,
      spatialWeightedResidual,ite_eq_right (not_le.mpr h)]
    ring

theorem spatialRegular_continuousOn : ContinuousOn hypergeometricF (Ico (0:ℝ) 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  exact (F_derivative_series (by
    rw [Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact hs.2)).continuousAt

theorem spatialRegularFirst_continuousOn :
    ContinuousOn regularSolution.firstDerivative (Ico (0:ℝ) 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  exact (F_second_derivative_series (by
    rw [Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact hs.2)).continuousAt

theorem spatialRegular_min_mapsTo {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    MapsTo (fun s : ℝ => min s p) (Icc 0 1) (Ico 0 1) := fun _ hs =>
  ⟨le_min hs.1 hp.1.le,(min_le_right _ _).trans_lt hp.2⟩

theorem spatialRegular_reflectedMax_mapsTo {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    MapsTo (fun s : ℝ => 1-max s p) (Icc 0 1) (Ico 0 1) := fun _ hs =>
  ⟨sub_nonneg.mpr (max_le hs.2 hp.2.le),sub_lt_self _ (hp.1.trans_le (le_max_right _ _))⟩

private theorem spatialResidualFlux_continuousOn {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    ContinuousOn (spatialResidualFlux p) (Icc 0 1) := by
  have hLeft := spatialRegular_continuousOn.comp (continuous_id.min continuous_const).continuousOn
    (spatialRegular_min_mapsTo hp)
  have hRight := spatialRegular_continuousOn.comp
    (continuous_const.sub (continuous_id.max continuous_const)).continuousOn
    (spatialRegular_reflectedMax_mapsTo hp)
  exact (hLeft.const_mul (π/4)).mul hRight

private theorem spatialResidualPrimitive_continuousOn {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    ContinuousOn (spatialResidualPrimitive p) (Icc 0 1) := by
  have hEq : spatialResidualPrimitive p = fun s =>
      if s≤p then π*hypergeometricF (1-p)*spatialDirichletLeft s
      else -π*hypergeometricF p*spatialDirichletLeft (1-s)+1 := by
    funext s
    by_cases hs : s≤p
    · rw [ite_eq_left hs,spatialResidualPrimitive_left hs]
    · rw [ite_eq_right hs,spatialResidualPrimitive_right hp (le_of_not_ge hs)]
  rw [hEq]
  change ContinuousOn ((Iic p).piecewise
    (fun s => π*hypergeometricF (1-p)*spatialDirichletLeft s)
    (fun s => -π*hypergeometricF p*spatialDirichletLeft (1-s)+1)) (Icc 0 1)
  apply ContinuousOn.piecewise
  · intro s hs
    change s∈Icc (0:ℝ) 1∩frontier (Iic p) at hs
    rw [frontier_Iic,mem_inter_iff,mem_singleton_iff] at hs
    rw [hs.2,spatialResidualPrimitives_match hp]
  · intro s hs
    change s∈Icc (0:ℝ) 1∩closure (Iic p) at hs
    rw [isClosed_Iic.closure_eq] at hs
    apply ContinuousAt.continuousWithinAt
    exact (spatialDirichletLeft_continuousAt (by
      rw [Real.norm_eq_abs,abs_of_nonneg hs.1.1]
      exact hs.2.trans_lt hp.2)).const_mul _
  · intro s hs
    rw [compl_Iic,closure_Ioi] at hs
    apply ContinuousAt.continuousWithinAt
    exact (((spatialDirichletLeft_continuousAt (show ‖1-s‖<1 by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1.2)]
      linarith only [hp.1,show p≤s from hs.2])).comp
      (continuousAt_const.sub continuousAt_id)).const_mul _).add continuousAt_const

private theorem spatialResidualPotential_intervalIntegrable {p a b : ℝ}
    (hp : p∈Ioo (0:ℝ) 1) (ha : 0≤a) (hb : b≤1) (hab : a≤b) :
    IntervalIntegrable (spatialResidualFluxDerivative p) volume a b := by
  have hL : ContinuousOn (fun s : ℝ => (π/4)*hypergeometricF (1-p)*regularSolution.firstDerivative s)
      (Icc 0 p) := (spatialRegularFirst_continuousOn.mono fun _ hs => ⟨hs.1,hs.2.trans_lt hp.2⟩).const_mul _
  have hR : ContinuousOn (fun s : ℝ => -(π/4)*hypergeometricF p*regularSolution.firstDerivative (1-s))
      (Icc p 1) := (spatialRegularFirst_continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn fun s hs =>
        ⟨sub_nonneg.mpr hs.2,sub_lt_self _ (hp.1.trans_le hs.1)⟩).const_mul _
  have hIL : IntegrableOn (spatialResidualFluxDerivative p) (Ioc 0 p) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (integrableOn_congr_fun (fun s hs => ?_) measurableSet_Ioo).2
      (hL.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    rw [spatialResidualFluxDerivative,ite_eq_left hs.2]
  have hIR : IntegrableOn (spatialResidualFluxDerivative p) (Ioc p 1) volume := by
    refine (integrableOn_congr_fun (fun s hs => ?_) measurableSet_Ioc).2
      (hR.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [spatialResidualFluxDerivative,ite_eq_right (not_lt.mpr hs.1.le)]
  have hI := hIL.union hIR
  rw [Ioc_union_Ioc_eq_Ioc hp.1.le hp.2.le] at hI
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hI.mono_set (Ioc_subset_Ioc ha hb)

private theorem spatialResidualFlux_intervalIntegral {p a b : ℝ}
    (hp : p∈Ioo (0:ℝ) 1) (ha : 0≤a) (hb : b≤1) (hab : a≤b) :
    (∫ s in a..b, spatialResidualFlux p s) = spatialResidualPrimitive p b-spatialResidualPrimitive p a := by
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((spatialResidualPrimitive_continuousOn hp).mono hsub)
    (fun _ hs => spatialResidualPrimitive_jet hp ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩)
    (((spatialResidualFlux_continuousOn hp).mono hsub).intervalIntegrable_of_Icc hab)

private theorem spatialResidualPrimitive_endpoints {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialResidualPrimitive p 0 = 0 ∧ spatialResidualPrimitive p 1 = 1 := by
  constructor
  · rw [spatialResidualPrimitive_left hp.1.le,spatialDirichletLeft_zero,mul_zero]
  · rw [spatialResidualPrimitive_right hp hp.2.le,sub_self,spatialDirichletLeft_zero,mul_zero,zero_add]

private theorem spatialResidual_flux_linear {p a b : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (ha : 0≤a) (hb : b≤1) (hab : a≤b) (m c : ℝ) :
    (∫ r in a..b, (m*r+c)*spatialResidualFluxDerivative p r) =
      (m*b+c)*spatialResidualFlux p b-(m*a+c)*spatialResidualFlux p a-
        m*(spatialResidualPrimitive p b-spatialResidualPrimitive p a) := by
  have hφ (r : ℝ) : HasDerivAt (fun r : ℝ => m*r+c) m r := by
    simpa only [mul_one,id] using ((hasDerivAt_id r).const_mul m).add_const c
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := fun r : ℝ => m*r+c) (u' := fun _ => m)
    (v := spatialResidualFlux p) (v' := spatialResidualFluxDerivative p)
    (a := a) (b := b) (((continuous_id.const_mul m).add continuous_const).continuousOn)
    ((spatialResidualFlux_continuousOn hp).mono (by
      rw [uIcc_of_le hab]
      exact Icc_subset_Icc ha hb))
    (fun r _ => (hφ r).hasDerivWithinAt)
    (fun r hr => spatialResidualFlux_rightJet (by
      rw [min_eq_left hab,max_eq_right hab] at hr
      exact ⟨ha.trans_lt hr.1,hr.2.trans_le hb⟩))
    (continuous_const.intervalIntegrable _ _) (spatialResidualPotential_intervalIntegrable hp ha hb hab)
  rwa [intervalIntegral.integral_const_mul,spatialResidualFlux_intervalIntegral hp ha hb hab] at h

private theorem spatialResidual_convolution_left {p s : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (hs : s∈Ioo (0:ℝ) 1) :
    (∫ r in (0:ℝ)..s, r*(1-s)*spatialResidualFluxDerivative p r) =
      s*(1-s)*spatialResidualFlux p s-(1-s)*spatialResidualPrimitive p s := by
  simpa only [add_zero,mul_zero,zero_mul,sub_zero,mul_comm (1-s),
    (spatialResidualPrimitive_endpoints hp).1] using
      spatialResidual_flux_linear hp le_rfl hs.2.le hs.1.le (1-s) 0

private theorem spatialResidual_convolution_right {p s : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (hs : s∈Ioo (0:ℝ) 1) :
    (∫ r in s..(1:ℝ), s*(1-r)*spatialResidualFluxDerivative p r) =
      -(s*(1-s)*spatialResidualFlux p s)+s*(1-spatialResidualPrimitive p s) := by
  have he (r : ℝ) : s*(1-r) = -s*r+s := by ring
  simp_rw [he]
  rw [spatialResidual_flux_linear hp hs.1.le le_rfl hs.2.le,
    (spatialResidualPrimitive_endpoints hp).2]
  ring

theorem spatialWeightedResidual_convolution {p s : ℝ} (hp : p∈Ioo (0:ℝ) 1)
    (hs : s∈Ioo (0:ℝ) 1) :
    spatialWeightedResidual p s+
      (∫ r in Ioo (0:ℝ) 1, (min s r-s*r)*(spatialWeightedResidual p r/(4*r*(1-r)))) =
      s-(if p<s then 1 else 0) := by
  let G₀ := fun r : ℝ => min s r-s*r
  have hG : Continuous G₀ := by dsimp only [G₀]; fun_prop
  have hL := (spatialResidualPotential_intervalIntegrable hp le_rfl hs.2.le hs.1.le).continuousOn_mul
    hG.continuousOn
  have hR := (spatialResidualPotential_intervalIntegrable hp hs.1.le le_rfl hs.2.le).continuousOn_mul
    hG.continuousOn
  have hE : (∫ r in Ioo (0:ℝ) 1, G₀ r*spatialResidualPotential p r) =
      ∫ r in (0:ℝ)..1, G₀ r*spatialResidualFluxDerivative p r := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_ae measurableSet_Ioo
    have hpNull : ∀ᵐ r ∂(volume : Measure ℝ), r≠p := by simp [ae_iff]
    filter_upwards [hpNull] with r hr hr'
    rw [spatialResidualFluxDerivative_eq_potential hr' hr]
  have hEL : (∫ r in (0:ℝ)..s, G₀ r*spatialResidualFluxDerivative p r) =
      ∫ r in (0:ℝ)..s, r*(1-s)*spatialResidualFluxDerivative p r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs.1.le] at hr
    dsimp only [G₀]
    rw [min_eq_right hr.2]
    ring
  have hER : (∫ r in s..(1:ℝ), G₀ r*spatialResidualFluxDerivative p r) =
      ∫ r in s..(1:ℝ), s*(1-r)*spatialResidualFluxDerivative p r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs.2.le] at hr
    dsimp only [G₀]
    rw [min_eq_left hr.1]
    ring
  change spatialWeightedResidual p s+(∫ r in Ioo (0:ℝ) 1, G₀ r*spatialResidualPotential p r)=_
  rw [hE,← intervalIntegral.integral_add_adjacent_intervals hL hR,hEL,hER,
    spatialResidual_convolution_left hp hs,spatialResidual_convolution_right hp hs,
    spatialResidualPrimitive]
  by_cases h : p<s
  · simp only [ite_eq_left h,ite_eq_right (not_le.mpr h)]
    ring
  · simp only [ite_eq_right h,ite_eq_left (le_of_not_gt h)]
    ring

theorem spatialWeightedResidual_cut_integral {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    (∫ s in Ioo (0:ℝ) 1, (s-(if p<s then 1 else 0))*(spatialWeightedResidual p s/(4*s*(1-s)))) =
      (π/4)*hypergeometricF p*hypergeometricF (1-p)-1 := by
  let f (s : ℝ) := (s-(if p<s then 1 else 0))*spatialResidualFluxDerivative p s
  have hL : ∀ s ∈ Ioc (0:ℝ) p, f s = s*spatialResidualFluxDerivative p s := by
    intro s hs
    simp [f,not_lt.mpr hs.2]
  have hR : ∀ s ∈ Ioc p 1, f s = (s-1)*spatialResidualFluxDerivative p s := by
    intro s hs
    simp [f,hs.1]
  have hLI : IntervalIntegrable f volume 0 p := by
    have h := (spatialResidualPotential_intervalIntegrable hp le_rfl hp.2.le hp.1.le).continuousOn_mul
      continuous_id.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.1.le] at h ⊢
    exact (integrableOn_congr_fun hL measurableSet_Ioc).2 h
  have hRI : IntervalIntegrable f volume p 1 := by
    have h := (spatialResidualPotential_intervalIntegrable hp hp.1.le le_rfl hp.2.le).continuousOn_mul
      (show Continuous (fun s : ℝ => s-1) from continuous_id.sub continuous_const).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.2.le] at h ⊢
    exact (integrableOn_congr_fun hR measurableSet_Ioc).2 h
  have hE : (∫ s in Ioo (0:ℝ) 1, (s-(if p<s then 1 else 0))*spatialResidualPotential p s) =
      ∫ s in (0:ℝ)..1, f s := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_ae measurableSet_Ioo
    have hpNull : ∀ᵐ s ∂(volume : Measure ℝ), s≠p := by simp [ae_iff]
    filter_upwards [hpNull] with s hs hs'
    dsimp only [f]
    rw [spatialResidualFluxDerivative_eq_potential hs' hs]
  have hEL : (∫ s in (0:ℝ)..p, f s) = ∫ s in (0:ℝ)..p, s*spatialResidualFluxDerivative p s := by
    simp only [intervalIntegral.integral_of_le hp.1.le]
    exact setIntegral_congr_fun measurableSet_Ioc hL
  have hER : (∫ s in p..(1:ℝ), f s) = ∫ s in p..(1:ℝ), (s-1)*spatialResidualFluxDerivative p s := by
    simp only [intervalIntegral.integral_of_le hp.2.le]
    exact setIntegral_congr_fun measurableSet_Ioc hR
  change (∫ s in Ioo (0:ℝ) 1, (s-(if p<s then 1 else 0))*spatialResidualPotential p s) = _
  rw [hE,← intervalIntegral.integral_add_adjacent_intervals hLI hRI,hEL,hER]
  have hLeft := spatialResidual_flux_linear hp le_rfl hp.2.le hp.1.le 1 0
  simp only [one_mul,add_zero,zero_mul,sub_zero,(spatialResidualPrimitive_endpoints hp).1] at hLeft
  have hRight := spatialResidual_flux_linear hp hp.1.le le_rfl hp.2.le 1 (-1)
  simp only [one_mul,← sub_eq_add_neg,sub_self,zero_mul,zero_sub,
    (spatialResidualPrimitive_endpoints hp).2] at hRight
  rw [hLeft,hRight,spatialResidualFlux_left le_rfl]
  ring

/-- Removing the prescribed cut jump leaves the regular part of the weighted residual. -/
theorem spatialWeightedResidual_regular_part {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    let R (s : ℝ) := spatialWeightedResidual p s+(if s≤p then 0 else 1)-s
    ContinuousOn R (Icc 0 1) ∧ DifferentiableOn ℝ R (Ioo 0 1) ∧
    ContinuousOn (deriv R) (Ioo 0 1) ∧
    ∀ s∈Ioo (0:ℝ) 1, s≠p → HasDerivAt (deriv R) (spatialWeightedResidual p s/(4*spatialWeight s^2)) s := by
  let R (s : ℝ) := spatialResidualPrimitive p s-s
  have hR (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : HasDerivAt R (spatialResidualFlux p s-1) s :=
    (spatialResidualPrimitive_jet hp hs).sub (hasDerivAt_id s)
  have hEq : EqOn (deriv R) (fun s => spatialResidualFlux p s-1) (Ioo (0:ℝ) 1) :=
    fun s hs => (hR s hs).deriv
  change ContinuousOn R (Icc 0 1) ∧ DifferentiableOn ℝ R (Ioo 0 1) ∧
    ContinuousOn (deriv R) (Ioo 0 1) ∧
    ∀ s∈Ioo (0:ℝ) 1, s≠p → HasDerivAt (deriv R) (spatialWeightedResidual p s/(4*spatialWeight s^2)) s
  refine ⟨(spatialResidualPrimitive_continuousOn hp).sub continuous_id.continuousOn,
    fun s hs => (hR s hs).differentiableAt.differentiableWithinAt,
    (((spatialResidualFlux_continuousOn hp).mono Ioo_subset_Icc_self).sub continuous_const.continuousOn).congr hEq,?_⟩
  intro s hs hn
  have hD : HasDerivAt (spatialResidualFlux p) (spatialResidualFluxDerivative p s) s := by
    rcases lt_or_gt_of_ne hn with h|h
    · have hL := (((regularSolution.hasDerivAt_value s hs).const_mul (π/4)).mul_const
        (hypergeometricF (1-p))).congr_deriv (show _ = spatialResidualFluxDerivative p s by
        rw [spatialResidualFluxDerivative,ite_eq_left h]
        ring)
      exact hL.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds h) fun _ ht => spatialResidualFlux_left ht.le)
    · have hR := (((regularSolution.hasDerivAt_value (1-s) (reflect_mem hs)).comp s
        ((hasDerivAt_id s).const_sub 1)).const_mul ((π/4)*hypergeometricF p)).congr_deriv
        (show _ = spatialResidualFluxDerivative p s by
          rw [spatialResidualFluxDerivative,ite_eq_right (not_lt.mpr h.le)]
          ring)
      exact hR.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds h) fun _ ht => spatialResidualFlux_right ht.le)
  have hW : spatialWeight s^2=s*(1-s) := sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  rw [spatialResidualFluxDerivative_eq_potential hs hn,spatialResidualPotential] at hD
  rw [hW,show 4*(s*(1-s))=4*s*(1-s) by ring]
  exact (hD.sub_const 1).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ ht => hEq ht)

end
end PersymmetricExtremals.Chains.SineContinuum
