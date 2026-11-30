import PersymmetricExtremals.Chains.SineContinuum.SpatialWeakGreen
import PersymmetricExtremals.Chains.SineContinuum.SpatialReferenceResidual
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory StringMeasure
open scoped Topology Interval

noncomputable section

/-- The weighted cut in the piecewise affine Dirichlet representation. -/
def spatialWeightedCut (p s : ℝ) : ℝ := if s ≤ p then s else s-1

theorem spatialWeightedCut_eq {p s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    spatialWeightedCut p s=spatialWeight s*bridgeTest p s := by
  have hw : spatialWeight s≠0 := (bridgeWeight_pos hs).ne'
  by_cases h : s≤p
  · simp [spatialWeightedCut,bridgeTest,h,
      show bridgeWeight s=spatialWeight s from rfl, mul_div_cancel₀ _ hw]
  · simp [spatialWeightedCut,bridgeTest,h,Set.indicator_of_mem (show p∈Iio s from lt_of_not_ge h),
      show bridgeWeight s=spatialWeight s from rfl, mul_div_cancel₀ _ hw]

/-- The affine cut has the distributional source given by the derivative of the Dirac mass. -/
theorem spatialWeightedCut_weak {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (h0 : φ 0=0) (h1 : φ 1=0) :
    (∫ s in Ioo (0:ℝ) 1, -spatialWeightedCut p s*deriv (deriv φ) s)=-deriv φ p := by
  let L (s : ℝ) := -s*deriv (deriv φ) s
  let R (s : ℝ) := -(s-1)*deriv (deriv φ) s
  have hφ₂ := ((contDiff_succ_iff_deriv (n := 1)).mp
    (show ContDiff ℝ (1+1) φ from hφ)).2.2.continuous_deriv_one
  have hL : Continuous L := continuous_id.neg.mul hφ₂
  have hR : Continuous R := (continuous_id.sub continuous_const).neg.mul hφ₂
  rw [spatialWeakSecond_glue hp _ L R (hL.intervalIntegrable _ _) (hR.intervalIntegrable _ _)
    (fun s hs => by simp [spatialWeightedCut,L,hs.2.le])
    (fun s hs => by simp [spatialWeightedCut,R,not_le.mpr hs.1])]
  have hLA := spatialWeakSecond_branch hp.1.le id (fun _ => 1) (fun _ => 0) φ
    continuous_id.continuousOn continuous_const.continuousOn continuous_const.continuousOn hφ
    (fun s _ => hasDerivAt_id s) (fun s _ => hasDerivAt_const s (1:ℝ))
  have hRA := spatialWeakSecond_branch hp.2.le (fun s => s-1) (fun _ => 1) (fun _ => 0) φ
    (continuous_id.sub continuous_const).continuousOn continuous_const.continuousOn continuous_const.continuousOn hφ
    (fun s _ => (hasDerivAt_id s).sub_const 1) (fun s _ => hasDerivAt_const s (1:ℝ))
  dsimp [L,R] at *
  simp only [zero_mul,add_zero,one_mul] at hLA hRA
  rw [hLA,hRA,h0,h1]
  ring

/-- The weighted residual has the same Dirac derivative source with the spatial potential. -/
theorem spatialWeightedResidual_weak {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (h0 : φ 0=0) (h1 : φ 1=0) :
    (∫ s in Ioo (0:ℝ) 1, -spatialWeightedResidual p s*deriv (deriv φ) s+
      (spatialWeightedResidual p s/(4*spatialWeight s^2))*φ s)=-deriv φ p := by
  let gLeft (s : ℝ) := π*hypergeometricF (1-p)*spatialDirichletLeft s
  let gRight (s : ℝ) := -π*hypergeometricF p*spatialDirichletLeft (1-s)
  let dLeft (s : ℝ) := (π/4)*hypergeometricF (1-p)*hypergeometricF s
  let dRight (s : ℝ) := (π/4)*hypergeometricF p*hypergeometricF (1-s)
  let qLeft (s : ℝ) := (π/4)*hypergeometricF (1-p)*regularSolution.firstDerivative s
  let qRight (s : ℝ) := -(π/4)*hypergeometricF p*regularSolution.firstDerivative (1-s)
  have hSubL : Icc (0:ℝ) p⊆Ico 0 1 := fun _ hs => ⟨hs.1,hs.2.trans_lt hp.2⟩
  have hSubR : MapsTo (fun s : ℝ => 1-s) (Icc p 1) (Ico 0 1) := fun _ hs =>
    ⟨sub_nonneg.mpr hs.2,sub_lt_self _ (hp.1.trans_le hs.1)⟩
  have hA : ContinuousOn spatialDirichletLeft (Ico (0:ℝ) 1) := by
    intro s hs
    exact (spatialDirichletLeft_continuousAt (by rw [Real.norm_of_nonneg hs.1]; exact hs.2)).continuousWithinAt
  have hGL : ContinuousOn gLeft (Icc 0 p) := (hA.mono hSubL).const_mul _
  have hGR : ContinuousOn gRight (Icc p 1) :=
    (hA.comp (continuous_const.sub continuous_id).continuousOn hSubR).const_mul _
  have hDL : ContinuousOn dLeft (Icc 0 p) := (spatialRegular_continuousOn.mono hSubL).const_mul _
  have hDR : ContinuousOn dRight (Icc p 1) :=
    (spatialRegular_continuousOn.comp (continuous_const.sub continuous_id).continuousOn hSubR).const_mul _
  have hQL : ContinuousOn qLeft (Icc 0 p) := (spatialRegularFirst_continuousOn.mono hSubL).const_mul _
  have hQR : ContinuousOn qRight (Icc p 1) :=
    (spatialRegularFirst_continuousOn.comp (continuous_const.sub continuous_id).continuousOn hSubR).const_mul _
  have hGL' (s : ℝ) (hs : s∈Ioo (0:ℝ) p) : HasDerivAt gLeft (dLeft s) s := by
    refine ((spatialDirichletLeft_hasDerivAt ⟨hs.1,hs.2.trans hp.2⟩).const_mul _).congr_deriv ?_
    unfold dLeft
    ring
  have hGR' (s : ℝ) (hs : s∈Ioo p 1) : HasDerivAt gRight (dRight s) s := by
    have he := ((spatialDirichletLeft_hasDerivAt (reflect_mem ⟨hp.1.trans hs.1,hs.2⟩)).comp s
      ((hasDerivAt_id s).const_sub 1)).const_mul (-π*hypergeometricF p)
    apply he.congr_deriv
    unfold dRight
    ring
  have hDL' (s : ℝ) (hs : s∈Ioo (0:ℝ) p) : HasDerivAt dLeft (qLeft s) s :=
    (regularSolution.hasDerivAt_value s ⟨hs.1,hs.2.trans hp.2⟩).const_mul _
  have hDR' (s : ℝ) (hs : s∈Ioo p 1) : HasDerivAt dRight (qRight s) s := by
    have he := ((regularSolution.hasDerivAt_value (1-s) (reflect_mem ⟨hp.1.trans hs.1,hs.2⟩)).comp s
      ((hasDerivAt_id s).const_sub 1)).const_mul ((π/4)*hypergeometricF p)
    apply he.congr_deriv
    unfold qRight
    ring
  let F (s : ℝ) := -spatialWeightedResidual p s*deriv (deriv φ) s+
    (spatialWeightedResidual p s/(4*spatialWeight s^2))*φ s
  let L (s : ℝ) := -gLeft s*deriv (deriv φ) s+qLeft s*φ s
  let R (s : ℝ) := -gRight s*deriv (deriv φ) s+qRight s*φ s
  have hφ₂ := ((contDiff_succ_iff_deriv (n := 1)).mp
    (show ContDiff ℝ (1+1) φ from hφ)).2.2.continuous_deriv_one
  have hIL : IntervalIntegrable L volume 0 p :=
    ((hGL.neg.mul hφ₂.continuousOn).add (hQL.mul hφ.continuous.continuousOn)).intervalIntegrable_of_Icc hp.1.le
  have hIR : IntervalIntegrable R volume p 1 :=
    ((hGR.neg.mul hφ₂.continuousOn).add (hQR.mul hφ.continuous.continuousOn)).intervalIntegrable_of_Icc hp.2.le
  have hE (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : spatialWeight s^2=s*(1-s) :=
    sq_sqrt (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  have hEL : EqOn F L (Ioo (0:ℝ) p) := by
    intro s hs
    have h : s∈Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans hp.2⟩
    simp only [F,L,gLeft,qLeft,spatialWeightedResidual,ite_eq_left hs.2.le]
    congr 1
    unfold spatialDirichletLeft
    rw [hE s h]
    field_simp [h.1.ne',(sub_pos.mpr h.2).ne']
  have hER : EqOn F R (Ioo p 1) := by
    intro s hs
    have h : s∈Ioo (0:ℝ) 1 := ⟨hp.1.trans hs.1,hs.2⟩
    simp only [F,R,gRight,qRight,spatialWeightedResidual,ite_eq_right (not_le.mpr hs.1)]
    congr 1
    unfold spatialDirichletLeft
    rw [hE s h,sub_sub_cancel]
    field_simp [h.1.ne',(sub_pos.mpr h.2).ne']
  change (∫ s in Ioo (0:ℝ) 1, F s)=-deriv φ p
  rw [spatialWeakSecond_glue hp F L R hIL hIR hEL hER,
    spatialWeakSecond_branch hp.1.le gLeft dLeft qLeft φ hGL hDL hQL hφ hGL' hDL',
    spatialWeakSecond_branch hp.2.le gRight dRight qRight φ hGR hDR hQR hφ hGR' hDR']
  have hJ : gLeft p-gRight p=1 := by
    have hW := spatialDirichletLeft_wronskian hp
    have hπ : π*(1/π)=1 := mul_one_div_cancel pi_ne_zero
    dsimp only [gLeft,gRight]
    linear_combination π*hW+hπ
  have hD : dLeft p=dRight p := by dsimp only [dLeft,dRight]; ring
  have hL0 : gLeft 0=0 := by simp [gLeft]
  have hR1 : gRight 1=0 := by simp [gRight]
  rw [hL0,hR1,h0,h1,hD]
  linear_combination -(deriv φ p)*hJ

end
end PersymmetricExtremals.Chains.SineContinuum
