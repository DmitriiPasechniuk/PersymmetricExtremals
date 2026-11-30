import PersymmetricExtremals.Chains.SineContinuum.SpatialConcavity
import PersymmetricExtremals.Chains.SineContinuum.ThetaPeriods
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

/-- Left Dirichlet solution of the spatial Green equation, normalized by
the regular hypergeometric branch. -/
def spatialDirichletLeft (p : ℝ) : ℝ :=
  p*(1-p)*regularSolution.firstDerivative p

@[simp]
theorem spatialDirichletLeft_zero : spatialDirichletLeft 0 = 0 := by simp [spatialDirichletLeft]

theorem spatialDirichletLeft_pos {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    0 < spatialDirichletLeft p := by
  have hD : 0 < regularSolution.firstDerivative p := by
    rw [← (regularSolution.hasDerivAt_value p hp).deriv]
    exact spatialHypergeometric_derivative_pos hp
  exact mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) hD

theorem spatialDirichletLeft_continuousAt {p : ℝ} (hp : ‖p‖ < 1) :
    ContinuousAt spatialDirichletLeft p := by
  unfold spatialDirichletLeft
  exact ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul
    (F_second_derivative_series hp).continuousAt)

theorem spatialDirichletLeft_hasDerivAt {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt spatialDirichletLeft (hypergeometricF p/4) p := by
  have h := (spatialHypergeometric_divergence hp).1
  apply h.congr_of_eventuallyEq
  exact eventually_of_mem (isOpen_Ioo.mem_nhds hp) fun q hq => by
    change spatialDirichletLeft q = spatialWeight q^2 * deriv hypergeometricF q
    rw [spatialDirichletLeft,show spatialWeight q^2=q*(1-q) by
      exact sq_sqrt (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le)),
      show deriv hypergeometricF q = regularSolution.firstDerivative q from
        (regularSolution.hasDerivAt_value q hq).deriv]

theorem spatialDirichletLeft_wronskian {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    hypergeometricF p*spatialDirichletLeft (1-p)+
      spatialDirichletLeft p*hypergeometricF (1-p) = 1/π := by
  have h := periodRatio_weightedWronskian hp
  change p*(1-p)*(hypergeometricF p*(-π*regularSolution.firstDerivative (1-p))-
    (π*hypergeometricF (1-p))*regularSolution.firstDerivative p) = -1 at h
  apply mul_left_cancel₀ pi_ne_zero
  unfold spatialDirichletLeft
  rw [mul_one_div_cancel pi_ne_zero]
  linear_combination -h

theorem spatialDirichletLeft_le {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) :
    spatialDirichletLeft p ≤ p*hypergeometricF p/4 := by
  have hc : ContinuousOn spatialDirichletLeft (Icc (0:ℝ) p) := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    apply spatialDirichletLeft_continuousAt
    rw [Real.norm_eq_abs,abs_of_nonneg hq.1]
    exact hq.2.trans_lt hp.2
  obtain ⟨c,hc₀,hc₁⟩ := exists_hasDerivAt_eq_slope spatialDirichletLeft
    (fun q => hypergeometricF q/4) hp.1 hc
    (fun q hq => spatialDirichletLeft_hasDerivAt ⟨hq.1,hq.2.trans hp.2⟩)
  rw [spatialDirichletLeft_zero,sub_zero,sub_zero] at hc₁
  have hF := hypergeometricF_strictMonoOn.monotoneOn
    ⟨hc₀.1.le,hc₀.2.trans hp.2⟩ ⟨hp.1.le,hp.2⟩ hc₀.2.le
  have hE := (eq_div_iff hp.1.ne').mp hc₁
  have hB := mul_le_mul_of_nonneg_left hF hp.1.le
  nlinarith only [hE,hB]

/-- The Dirichlet Green kernel for (-partial_p^2+1/(4p(1-p)))
in the spatial parameter of §4. -/
def spatialDirichletGreen (s p : ℝ) : ℝ :=
  4*π*spatialDirichletLeft (min s p)*spatialDirichletLeft (1-max s p)

theorem spatialDirichletGreen_endpoints {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    spatialDirichletGreen s 0 = 0 ∧ spatialDirichletGreen s 1 = 0 := by
  simp [spatialDirichletGreen,min_eq_right hs.1.le,max_eq_left hs.1.le,
    min_eq_left hs.2.le,max_eq_right hs.2.le]

theorem spatialDirichletGreen_hasDerivAt_left {s p : ℝ} (hp : p∈Ioo (0:ℝ) s)
    (hs : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (spatialDirichletGreen s)
      (π*hypergeometricF p*spatialDirichletLeft (1-s)) p := by
  have h := ((spatialDirichletLeft_hasDerivAt ⟨hp.1,hp.2.trans hs.2⟩).const_mul (4*π)).mul_const
    (spatialDirichletLeft (1-s))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact eventually_of_mem (Iio_mem_nhds hp.2) fun q hq => by
    change q<s at hq
    rw [spatialDirichletGreen,min_eq_right hq.le,max_eq_left hq.le]

theorem spatialDirichletGreen_hasDerivAt_right {s p : ℝ} (hp : p∈Ioo s 1)
    (hs : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (spatialDirichletGreen s)
      (-π*spatialDirichletLeft s*hypergeometricF (1-p)) p := by
  have hp' : p∈Ioo (0:ℝ) 1 := ⟨hs.1.trans hp.1,hp.2⟩
  have h := ((spatialDirichletLeft_hasDerivAt (reflect_mem hp')).comp p
    ((hasDerivAt_id p).const_sub 1)).const_mul (4*π*spatialDirichletLeft s)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact eventually_of_mem (Ioi_mem_nhds hp.1) fun q hq => by
    change s<q at hq
    rw [spatialDirichletGreen,min_eq_left hq.le,max_eq_right hq.le]
    rfl

theorem spatialDirichletGreen_jump {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (deriv (spatialDirichletGreen s)) (𝓝[<] s)
      (𝓝 (π*hypergeometricF s*spatialDirichletLeft (1-s))) ∧
    Tendsto (deriv (spatialDirichletGreen s)) (𝓝[>] s)
      (𝓝 (-π*spatialDirichletLeft s*hypergeometricF (1-s))) ∧
    (-π*spatialDirichletLeft s*hypergeometricF (1-s))-
      (π*hypergeometricF s*spatialDirichletLeft (1-s)) = -1 := by
  have hF := (regularSolution.hasDerivAt_value s hs).continuousAt
  have hFc := ((regularSolution.hasDerivAt_value _ (reflect_mem hs)).comp s
    ((hasDerivAt_id s).const_sub 1)).continuousAt
  have hL := (hF.const_mul π |>.mul_const (spatialDirichletLeft (1-s))).continuousWithinAt
    (s := Iio s)
  have hR := (hFc.const_mul (-π*spatialDirichletLeft s)).continuousWithinAt (s := Ioi s)
  refine ⟨hL.congr' ?_,hR.congr' ?_,?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hs.1] with p hp
    exact (spatialDirichletGreen_hasDerivAt_left hp hs).deriv.symm
  · filter_upwards [Ioo_mem_nhdsGT hs.2] with p hp
    exact (spatialDirichletGreen_hasDerivAt_right hp hs).deriv.symm
  · have h := spatialDirichletLeft_wronskian hs
    have hπ : π*(1/π)=1 := mul_one_div_cancel pi_ne_zero
    linear_combination -π*h - hπ

theorem spatialDirichletGreen_diagonal_le {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    spatialDirichletGreen s s ≤ s*(1-s) := by
  let A := spatialDirichletLeft s
  let B := spatialDirichletLeft (1-s)
  have ha : 0<A := spatialDirichletLeft_pos hs
  have hb : 0<B := spatialDirichletLeft_pos (reflect_mem hs)
  have hs₀ : 0 < 1-s := sub_pos.mpr hs.2
  have hA := spatialDirichletLeft_le hs
  have hB := spatialDirichletLeft_le (reflect_mem hs)
  have hW := spatialDirichletLeft_wronskian hs
  change hypergeometricF s*B+A*hypergeometricF (1-s)=1/π at hW
  have h₁ := mul_le_mul_of_nonneg_left hA ((mul_pos hs₀ hb).le)
  have h₂ := mul_le_mul_of_nonneg_left hB ((mul_pos hs.1 ha).le)
  change A≤s*hypergeometricF s/4 at hA
  change B≤(1-s)*hypergeometricF (1-s)/4 at hB
  have h₀ : A*B ≤ s*(1-s)*(1/π)/4 := by
    rw [← hW]
    dsimp only [A,B] at h₁ h₂ ⊢
    nlinarith only [h₁,h₂]
  unfold spatialDirichletGreen
  rw [min_self,max_self]
  change 4*π*A*B ≤ _
  calc
    _ ≤ (4*π)*(s*(1-s)*(1/π)/4) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₀ (by positivity)
    _ = _ := by field_simp [pi_ne_zero]

end
end PersymmetricExtremals.Chains.SineContinuum
