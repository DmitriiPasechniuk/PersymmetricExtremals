import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenODE
import PersymmetricExtremals.Chains.SineContinuum.SpatialGreenResidual
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- The boundary formula for one smooth branch of the weak second derivative. -/
theorem spatialWeakSecond_branch {a b : ℝ} (hab : a≤b) (G D Q φ : ℝ → ℝ)
    (hG : ContinuousOn G (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hQ : ContinuousOn Q (Icc a b)) (hφ : ContDiff ℝ 2 φ)
    (hG' : ∀ p∈Ioo a b, HasDerivAt G (D p) p) (hD' : ∀ p∈Ioo a b, HasDerivAt D (Q p) p) :
    (∫ p in a..b, -G p*deriv (deriv φ) p+Q p*φ p)=
      (-G b*deriv φ b+D b*φ b)-(-G a*deriv φ a+D a*φ a) := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) φ from hφ)).2.2
  have hφ₂ := hφ₁.continuous_deriv_one
  let A (p : ℝ) := -G p*deriv φ p+D p*φ p
  let B (p : ℝ) := -G p*deriv (deriv φ) p+Q p*φ p
  have hA : ContinuousOn A (Icc a b) :=
    (hG.neg.mul hφ₁.continuous.continuousOn).add (hD.mul hφ.continuous.continuousOn)
  have hB : ContinuousOn B (Icc a b) :=
    (hG.neg.mul hφ₂.continuousOn).add (hQ.mul hφ.continuous.continuousOn)
  have hd (p : ℝ) (hp : p∈Ioo a b) : HasDerivAt A (B p) p := by
    have hF := (hφ.differentiable (by norm_num) p).hasDerivAt
    have hF' := (hφ₁.differentiable (by norm_num) p).hasDerivAt
    have h := ((hG' p hp).neg.mul hF').add ((hD' p hp).mul hF)
    convert h using 1
    simp only [B, Pi.neg_apply]
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hA hd (hB.intervalIntegrable_of_Icc hab)

/-- Split the weak integral at the pole, omitting the measure-zero singleton. -/
theorem spatialWeakSecond_glue {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) (F L R : ℝ → ℝ)
    (hL : IntervalIntegrable L volume 0 s) (hR : IntervalIntegrable R volume s 1)
    (hEL : EqOn F L (Ioo 0 s)) (hER : EqOn F R (Ioo s 1)) :
    (∫ p in Ioo (0:ℝ) 1, F p)=(∫ p in (0:ℝ)..s, L p)+(∫ p in s..(1:ℝ), R p) := by
  have hIL : IntervalIntegrable F volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_congr_fun hEL measurableSet_Ioo).2 (hL.1.mono_set Ioo_subset_Ioc_self)
  have hIR : IntervalIntegrable F volume s 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_congr_fun hER measurableSet_Ioo).2 (hR.1.mono_set Ioo_subset_Ioc_self)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hIL hIR]
  rw [intervalIntegral.integral_of_le hs.1.le,intervalIntegral.integral_of_le hs.2.le]
  simp only [integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo hEL,setIntegral_congr_fun measurableSet_Ioo hER]
  simp only [intervalIntegral.integral_of_le hs.1.le,intervalIntegral.integral_of_le hs.2.le,
    integral_Ioc_eq_integral_Ioo]

/-- The spatial Green kernel has the unit Dirac source, in weak form. -/
theorem spatialDirichletGreen_weak {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (h0 : φ 0=0) (h1 : φ 1=0) :
    (∫ p in Ioo (0:ℝ) 1, -spatialDirichletGreen s p*deriv (deriv φ) p+
      (spatialDirichletGreen s p/(4*spatialWeight p^2))*φ p)=φ s := by
  let G := spatialDirichletGreen s
  let Dₗ (p : ℝ) := π*hypergeometricF p*spatialDirichletLeft (1-s)
  let Dᵣ (p : ℝ) := -π*spatialDirichletLeft s*hypergeometricF (1-p)
  let Qₗ (p : ℝ) := π*regularSolution.firstDerivative p*spatialDirichletLeft (1-s)
  let Qᵣ (p : ℝ) := π*spatialDirichletLeft s*regularSolution.firstDerivative (1-p)
  have hG := spatialDirichletGreen_continuousOn hs
  have hSubL : Icc (0:ℝ) s⊆Ico 0 1 := fun _ hp => ⟨hp.1,hp.2.trans_lt hs.2⟩
  have hSubR : MapsTo (fun p : ℝ => 1-p) (Icc s 1) (Ico 0 1) := fun _ hp =>
    ⟨sub_nonneg.mpr hp.2,sub_lt_self _ (hs.1.trans_le hp.1)⟩
  have hCL : ContinuousOn Dₗ (Icc 0 s) :=
    ((spatialRegular_continuousOn.mono hSubL).const_mul π).mul_const _
  have hCR : ContinuousOn Dᵣ (Icc s 1) :=
    (spatialRegular_continuousOn.comp (continuous_const.sub continuous_id).continuousOn hSubR).const_mul _
  have hQL : ContinuousOn Qₗ (Icc 0 s) :=
    ((spatialRegularFirst_continuousOn.mono hSubL).const_mul π).mul_const _
  have hQR : ContinuousOn Qᵣ (Icc s 1) :=
    (spatialRegularFirst_continuousOn.comp (continuous_const.sub continuous_id).continuousOn hSubR).const_mul _
  have hDL (p : ℝ) (hp : p∈Ioo (0:ℝ) s) : HasDerivAt Dₗ (Qₗ p) p :=
    ((regularSolution.hasDerivAt_value p ⟨hp.1,hp.2.trans hs.2⟩).const_mul π).mul_const _
  have hDR (p : ℝ) (hp : p∈Ioo s 1) : HasDerivAt Dᵣ (Qᵣ p) p := by
    have h := ((regularSolution.hasDerivAt_value (1-p) (reflect_mem ⟨hs.1.trans hp.1,hp.2⟩)).comp p
      ((hasDerivAt_id p).const_sub 1)).const_mul (-π*spatialDirichletLeft s)
    apply h.congr_deriv
    unfold Qᵣ
    ring
  have hL := spatialWeakSecond_branch hs.1.le G Dₗ Qₗ φ
    (hG.mono (Icc_subset_Icc_right hs.2.le)) hCL hQL hφ
    (fun _ hp => spatialDirichletGreen_hasDerivAt_left hp hs) hDL
  have hR := spatialWeakSecond_branch hs.2.le G Dᵣ Qᵣ φ
    (hG.mono (Icc_subset_Icc_left hs.1.le)) hCR hQR hφ
    (fun _ hp => spatialDirichletGreen_hasDerivAt_right hp hs) hDR
  let F (p : ℝ) := -G p*deriv (deriv φ) p+G p/(4*spatialWeight p^2)*φ p
  let L (p : ℝ) := -G p*deriv (deriv φ) p+Qₗ p*φ p
  let R (p : ℝ) := -G p*deriv (deriv φ) p+Qᵣ p*φ p
  have hEL : EqOn F L (Ioo (0:ℝ) s) := by
    intro p hp
    have h := spatialDirichletGreen_second hs ⟨hp.1,hp.2.trans hs.2⟩ hp.2.ne
    have hh : HasDerivAt Dₗ _ p := h.congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioo.mem_nhds hp) (fun _ hq => (spatialDirichletGreen_hasDerivAt_left hq hs).deriv.symm))
    dsimp only [F,L]
    rw [hh.unique (hDL p hp)]
  have hER : EqOn F R (Ioo s 1) := by
    intro p hp
    have h := spatialDirichletGreen_second hs ⟨hs.1.trans hp.1,hp.2⟩ hp.1.ne'
    have hh : HasDerivAt Dᵣ _ p := h.congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioo.mem_nhds hp) (fun _ hq => (spatialDirichletGreen_hasDerivAt_right hq hs).deriv.symm))
    dsimp only [F,R]
    rw [hh.unique (hDR p hp)]
  have hIL : IntervalIntegrable L volume 0 s :=
    (((hG.mono (Icc_subset_Icc_right hs.2.le)).neg.mul
      ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) φ from hφ)).2.2.continuous_deriv_one.continuousOn).add
      (hQL.mul hφ.continuous.continuousOn)).intervalIntegrable_of_Icc hs.1.le
  have hIR : IntervalIntegrable R volume s 1 :=
    (((hG.mono (Icc_subset_Icc_left hs.1.le)).neg.mul
      ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) φ from hφ)).2.2.continuous_deriv_one.continuousOn).add
      (hQR.mul hφ.continuous.continuousOn)).intervalIntegrable_of_Icc hs.2.le
  change (∫ p in Ioo (0:ℝ) 1, F p)=φ s
  rw [spatialWeakSecond_glue hs F L R hIL hIR hEL hER,hL,hR]
  have hEnds := spatialDirichletGreen_endpoints hs
  have hJump : Dᵣ s-Dₗ s = -1 := (spatialDirichletGreen_jump hs).2.2
  change G 0=0 ∧ G 1=0 at hEnds
  rw [hEnds.1,hEnds.2,h0,h1]
  linear_combination -(φ s)*hJump

end
end PersymmetricExtremals.Chains.SineContinuum
