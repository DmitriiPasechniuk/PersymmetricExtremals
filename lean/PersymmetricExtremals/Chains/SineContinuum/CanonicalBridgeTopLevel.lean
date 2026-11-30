import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeFirstMode
import PersymmetricExtremals.Chains.StringMeasure.BridgeTopLevel
import Mathlib.MeasureTheory.Integral.Prod

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Filter Set Real
open scoped InnerProductSpace

noncomputable section

private theorem unitDirichlet_nonneg (p q : UnitPoint) :
    0 ≤ min (p:ℝ) (q:ℝ)-(p:ℝ)*(q:ℝ) := by
  rcases le_total (p:ℝ) q with h | h
  · rw [min_eq_left h,← mul_one_sub]
    exact mul_nonneg p.property.1.le (sub_nonneg.2 q.property.2.le)
  · rw [min_eq_right h,mul_comm (p:ℝ),← mul_one_sub]
    exact mul_nonneg q.property.1.le (sub_nonneg.2 p.property.2.le)

private theorem canonicalBridgeSchurWeight_bounds (p q : UnitPoint) :
    0 ≤ canonicalBridgeSchurWeight p q ∧ canonicalBridgeSchurWeight p q ≤ 1 := by
  have hP := mul_pos p.property.1 (sub_pos.2 p.property.2)
  refine ⟨div_nonneg (unitDirichlet_nonneg p q) hP.le,(div_le_one hP).2 ?_⟩
  rcases le_total (p:ℝ) q with h | h
  · rw [min_eq_left h,← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) p.property.1.le
  · rw [min_eq_right h,mul_comm (p:ℝ) (q:ℝ),← mul_one_sub]
    exact mul_le_mul_of_nonneg_right h (sub_nonneg.2 p.property.2.le)

private theorem canonicalBridge_schur_pointwise (p q : UnitPoint) (a b : ℝ) :
    2*bridgeKernel p q*a*b ≤ canonicalBridgeSchurWeight p q*a^2+canonicalBridgeSchurWeight q p*b^2 := by
  let w := bridgeWeight p
  let v := bridgeWeight q
  let G := min (p:ℝ) (q:ℝ)-(p:ℝ)*(q:ℝ)
  have hw : 0 < w := bridgeWeight_pos p.property
  have hv : 0 < v := bridgeWeight_pos q.property
  have hW : w^2 = (p:ℝ)*(1-(p:ℝ)) := sq_sqrt (mul_nonneg p.property.1.le (sub_nonneg.2 p.property.2.le))
  have hV : v^2 = (q:ℝ)*(1-(q:ℝ)) := sq_sqrt (mul_nonneg q.property.1.le (sub_nonneg.2 q.property.2.le))
  unfold canonicalBridgeSchurWeight bridgeKernel
  rw [min_comm (q:ℝ) (p:ℝ),mul_comm (q:ℝ) (p:ℝ),← hW,← hV]
  change 2*(G/(w*v))*a*b ≤ G/w^2*a^2+G/v^2*b^2
  apply sub_nonneg.1
  have he : G/w^2*a^2+G/v^2*b^2-2*(G/(w*v))*a*b =
      G*(a*v-b*w)^2/(w^2*v^2) := by
    field_simp [hw.ne',hv.ne']
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (unitDirichlet_nonneg p q) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem canonicalBridge_quadratic_le_half (f : BridgeL2 canonicalBridgeMeasure) :
    ⟪f,bridgeIntegralOperator canonicalBridgeMeasure f⟫_ℝ ≤ (1/2:ℝ)*‖f‖^2 := by
  let μ := canonicalBridgeMeasure
  let K := bridgeIntegralOperator μ
  let A := canonicalBridgeSchurWeight
  let H (x : UnitPoint × UnitPoint) := bridgeKernel x.1 x.2*(f x.1*f x.2)
  let L (x : UnitPoint × UnitPoint) := A x.1 x.2*(f x.1)^2
  let R (x : UnitPoint × UnitPoint) := A x.2 x.1*(f x.2)^2
  have hF : MemLp (f : UnitPoint → ℝ) 2 μ := Lp.memLp f
  have hF1 : Integrable (f : UnitPoint → ℝ) μ := hF.integrable (by norm_num)
  have hF2 : Integrable (fun s => (f s)^2) μ := by
    simp only [pow_two]
    change Integrable ((f : UnitPoint → ℝ)*(f : UnitPoint → ℝ)) μ
    exact hF.integrable_mul hF
  have hAm : Measurable (fun x : UnitPoint × UnitPoint => A x.1 x.2) := by
    unfold A canonicalBridgeSchurWeight
    fun_prop
  have hKm : Measurable (fun x : UnitPoint × UnitPoint => bridgeKernel x.1 x.2) := by
    unfold bridgeKernel bridgeWeight
    fun_prop
  have hH : Integrable H (μ.prod μ) := by
    apply (hF1.mul_prod hF1).bdd_mul hKm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [← bridgeRepresenter_inner x.1 x.2]
      simpa only [bridgeRepresenter_norm,one_mul] using
        norm_inner_le_norm (𝕜 := ℝ) (bridgeRepresenter x.1) (bridgeRepresenter x.2)
  have hL : Integrable L (μ.prod μ) := by
    apply (hF2.comp_fst μ).bdd_mul hAm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (canonicalBridgeSchurWeight_bounds x.1 x.2).1]
      exact (canonicalBridgeSchurWeight_bounds x.1 x.2).2
  have hR : Integrable R (μ.prod μ) := hL.swap
  have hInner : (∫ x, H x ∂μ.prod μ) = ⟪f,K f⟫_ℝ := by
    rw [integral_prod _ hH,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [bridgeIntegralOperator_ae μ f] with p hp
    have hE : (fun q : UnitPoint => H (p,q)) = fun q : UnitPoint => f p*(bridgeKernel p q*f q) := by
      funext q
      unfold H
      ring
    rw [hE,integral_const_mul]
    change f p*(∫ t : UnitPoint, bridgeKernel p t*f t ∂μ) = ⟪f p,K f p⟫_ℝ
    change K f p = ∫ t : UnitPoint, bridgeKernel p t*f t ∂μ at hp
    rw [← hp,Real.inner_apply,mul_comm]
  have hMass : (∫ p, (f p)^2 ∂μ) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change (f p)^2 = ⟪f p,f p⟫_ℝ
      rw [Real.inner_apply,pow_two]
  have hLeft : (∫ x, L x ∂μ.prod μ) = (1/2:ℝ)*‖f‖^2 := by
    rw [integral_prod _ hL,← hMass,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change (∫ q, A p q*(f p)^2 ∂μ) = (1/2:ℝ)*(f p)^2
      rw [integral_mul_const,canonicalBridgeSchurWeight_integral p]
  have hRight : (∫ x, R x ∂μ.prod μ) = (1/2:ℝ)*‖f‖^2 := by
    exact (integral_prod_swap L).trans hLeft
  have hI := integral_mono (hH.const_mul (2:ℝ)) (hL.add hR)
    (fun x => by
      change 2*(bridgeKernel x.1 x.2*(f x.1*f x.2)) ≤
        A x.1 x.2*(f x.1)^2+A x.2 x.1*(f x.2)^2
      rw [← mul_assoc,← mul_assoc]
      exact canonicalBridge_schur_pointwise x.1 x.2 (f x.1) (f x.2))
  change (∫ x, 2*H x ∂μ.prod μ) ≤ (∫ x, L x+R x ∂μ.prod μ) at hI
  rw [integral_const_mul,integral_add hL hR,hInner,hLeft,hRight] at hI
  exact (by linarith only [hI] : ⟪f,K f⟫_ℝ ≤ (1/2:ℝ)*‖f‖^2)

theorem canonicalBridge_first_level :
    (bridgeIntegralData canonicalBridgeMeasure).eigenvalue 0 = 1/2 := by
  classical
  let D := bridgeIntegralData canonicalBridgeMeasure
  change D.eigenvalue 0 = 1/2
  apply le_antisymm
  · cases h : spectralNext D.summable (spectralSelected D.summable 0) with
    | none =>
      change spectralSorted D.summable 0 ≤ 1/2
      rw [spectralSorted,h]
      norm_num
    | some i =>
      change spectralSorted D.summable 0 ≤ 1/2
      rw [spectralSorted_eq D.summable h]
      have hQ := canonicalBridge_quadratic_le_half (D.basis i)
      rw [D.diagonal_eq,D.basis.orthonormal.norm_eq_one,one_pow,mul_one] at hQ
      exact hQ
  · have hQ := D.quadratic_le_eigenvalue 0 canonicalBridgeWeightMode (by simp [spectralSelected])
    rw [canonicalBridgeWeightMode_eigen,real_inner_smul_right,real_inner_self_eq_norm_sq] at hQ
    exact le_of_mul_le_mul_right hQ (sq_pos_of_pos (norm_pos_iff.2 canonicalBridgeWeightMode_ne_zero))

end
end PersymmetricExtremals.Chains.SineContinuum
