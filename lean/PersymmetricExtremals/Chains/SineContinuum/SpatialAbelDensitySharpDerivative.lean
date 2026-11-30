import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelPhiSharpDerivative
import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelConvolutionDerivatives

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

private def sharpKernel (k : ℕ) (v t : ℝ) : ℝ :=
  t^k*iteratedDeriv (k+1) profileAbelPhi (v*t)/sqrt (1-t)

private def momentExponent (k : ℕ) : ℝ := -(k:ℝ)-1/2

private def betaEnvelope (t : ℝ) : ℝ := t^(-(3/4:ℝ))/sqrt (1-t)

private theorem scaled_mem {v t : ℝ} (hv : v∈Ioc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    v*t∈Ioo (0:ℝ) 1 :=
  ⟨mul_pos hv.1 ht.1,(mul_lt_of_lt_one_right hv.1 ht.2).trans_le hv.2⟩

private theorem sharpKernel_aestronglyMeasurable (k : ℕ) {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    AEStronglyMeasurable (sharpKernel k v) (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hD : ContinuousOn (iteratedDeriv (k+1) profileAbelPhi) (Ioo (0:ℝ) 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rw [iteratedDeriv_eq_iterate]
    exact ((spatialAbelPhi_analyticAt hx).iterated_deriv _).continuousAt
  have hX : ContinuousOn (fun t : ℝ => v*t) (Ioo (0:ℝ) 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have hL := hD.comp hX (fun _ ht => scaled_mem hv ht)
  have hS : ContinuousOn (fun t : ℝ => sqrt (1-t)) (Ioo (0:ℝ) 1) :=
    (continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn
  exact (((continuousOn_id.pow k).mul hL).div hS
    (fun _ ht => (sqrt_pos_of_pos (sub_pos.mpr ht.2)).ne')).aestronglyMeasurable measurableSet_Ioo

theorem spatialAbel_weightedLog_mul_bound {v t : ℝ}
    (hv : v∈Ioc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    (1-log (v*t))^2 ≤ (1-log v)^2*(1-log t)^2 := by
  have hvL := log_nonpos hv.1.le hv.2
  have htL := log_nonpos ht.1.le ht.2.le
  rw [log_mul hv.1.ne' ht.1.ne',← mul_pow]
  apply pow_le_pow_left₀ (by linarith only [hvL,htL]) _ 2
  nlinarith only [mul_nonneg (neg_nonneg.mpr hvL) (neg_nonneg.mpr htL)]

private theorem sharpKernel_log_bound (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v∈Ioc (0:ℝ) 1, ∀ t∈Ioo (0:ℝ) 1,
      ‖sharpKernel k v t‖ ≤ (C*v^(momentExponent k)*(1-log v)^2)*betaEnvelope t := by
  obtain ⟨A,hA,hB⟩ := spatialAbelPhi_iteratedDeriv_log_bound (k+1)
  refine ⟨81*A,by positivity,?_⟩
  intro v hv t ht
  let α := momentExponent k
  have hvT := scaled_mem hv ht
  have hD := hB (v*t) hvT
  rw [show (1/2:ℝ)-((k+1:ℕ):ℝ)=α by unfold α momentExponent; push_cast; ring] at hD
  have hL : (1-log (v*t))^2 ≤ (1-log v)^2*(81*t^(-(1/4:ℝ))) :=
    (spatialAbel_weightedLog_mul_bound hv ht).trans
      (mul_le_mul_of_nonneg_left (period_log_square_majorant ht) (sq_nonneg _))
  have hM := hD.trans
    (mul_le_mul_of_nonneg_left hL (mul_nonneg hA (rpow_nonneg hvT.1.le _)))
  have hT : 0≤t^k := pow_nonneg ht.1.le _
  rw [sharpKernel,norm_div,norm_mul,Real.norm_of_nonneg hT,Real.norm_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ t^k*(A*(v*t)^α*((1-log v)^2*(81*t^(-(1/4:ℝ)))))/sqrt (1-t) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hT) (sqrt_nonneg _)
    _ = _ := by
      rw [mul_rpow hv.1.le ht.1.le,← rpow_natCast, betaEnvelope]
      have hP : t^((k:ℕ):ℝ)*t^α*t^(-(1/4:ℝ))=t^(-(3/4:ℝ)) := by
        rw [← rpow_add ht.1,← rpow_add ht.1]
        congr 1
        unfold α momentExponent
        ring
      rw [← hP]
      ring

theorem spatialAbelConvolutionMoment_log_bound (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v∈Ioc (0:ℝ) 1,
      ‖spatialAbelConvolutionMoment k v‖ ≤ C*v^(-(k:ℝ)-1/2)*(1-log v)^2 := by
  obtain ⟨B,hB,hBd⟩ := sharpKernel_log_bound k
  have hE : IntegrableOn betaEnvelope (Ioo (0:ℝ) 1) := spatialAbel_beta_envelope_integrable
  have h0 : 0≤∫ t in Ioo (0:ℝ) 1,betaEnvelope t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg (rpow_nonneg ht.1.le _) (sqrt_nonneg _)
  refine ⟨B*(∫ t in Ioo (0:ℝ) 1,betaEnvelope t),mul_nonneg hB h0,?_⟩
  intro v hv
  let C := B*v^(momentExponent k)*(1-log v)^2
  have hI : IntegrableOn (sharpKernel k v) (Ioo (0:ℝ) 1) :=
    (hE.const_mul C).mono' (sharpKernel_aestronglyMeasurable k hv)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hBd v hv t ht)
  change ‖∫ t in Ioo (0:ℝ) 1,sharpKernel k v t‖≤_
  calc
    _ ≤ ∫ t in Ioo (0:ℝ) 1, ‖sharpKernel k v t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioo (0:ℝ) 1, C*betaEnvelope t := integral_mono_ae hI.norm
      (hE.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hBd v hv t ht)
    _ = _ := by rw [integral_const_mul]; unfold C momentExponent; ring

theorem spatialAbelConvolutionMoment_continuousOn (k : ℕ) :
    ContinuousOn (spatialAbelConvolutionMoment k) (Ioc (0:ℝ) 1) := by
  intro s hs
  obtain ⟨C,hC,hBd⟩ := sharpKernel_log_bound k
  let a := s/2
  have ha : 0<a := div_pos hs.1 (by norm_num)
  have has : a<s := by unfold a; linarith [hs.1]
  let α := momentExponent k
  have hα : α≤0 := by unfold α momentExponent; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let K (t : ℝ) := (C*a^α*(1-log a)^2)*betaEnvelope t
  change Tendsto (fun v => ∫ t in Ioo (0:ℝ) 1, sharpKernel k v t)
    (𝓝[Ioc (0:ℝ) 1] s) (𝓝 (∫ t in Ioo (0:ℝ) 1,sharpKernel k s t))
  apply tendsto_integral_filter_of_dominated_convergence K
  · filter_upwards [self_mem_nhdsWithin] with v hv using sharpKernel_aestronglyMeasurable k hv
  · have hNear : ∀ᶠ v in 𝓝[Ioc (0:ℝ) 1] s, a<v :=
      (show ∀ᶠ v in 𝓝 s, a<v from Ioi_mem_nhds has).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hNear] with v hv hav
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hM := rpow_le_rpow_of_nonpos ha hav.le hα
    have hL := Real.log_le_log ha hav.le
    have hW : (1-log v)^2≤(1-log a)^2 := pow_le_pow_left₀
      (by linarith [log_nonpos hv.1.le hv.2]) (by linarith) 2
    have hE : 0≤betaEnvelope t := div_nonneg (rpow_nonneg ht.1.le _) (sqrt_nonneg _)
    exact (hBd v hv t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hM hC) hW (sq_nonneg _) (mul_nonneg hC (rpow_nonneg ha.le _))) hE)
  · exact spatialAbel_beta_envelope_integrable.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hA : ContinuousAt (iteratedDeriv (k+1) profileAbelPhi) (s*t) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((spatialAbelPhi_analyticAt (scaled_mem hs ht)).iterated_deriv _).continuousAt
    have hV : ContinuousAt (fun v : ℝ => v*t) s := (continuous_id.mul_const t).continuousAt
    have hb : ContinuousAt (fun v => iteratedDeriv (k+1) profileAbelPhi (v*t)) s :=
      hA.comp_of_eq hV rfl
    have he : ContinuousAt (fun v => sharpKernel k v t) s :=
      (hb.const_mul (t^k)).div_const _
    exact he.continuousWithinAt.tendsto

/-- The finite combination of Abel convolution moments giving the derivative of order `n`. -/
def spatialAbelDensityDerivative (n : ℕ) (v : ℝ) : ℝ :=
  v*spatialAbelConvolutionMoment n v+(n:ℝ)*spatialAbelConvolutionMoment (n-1) v

theorem spatialAbelDensityDerivative_hasDerivAt (n : ℕ) {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (spatialAbelDensityDerivative n) (spatialAbelDensityDerivative (n+1) v) v := by
  have h := ((hasDerivAt_id v).mul (spatialAbelConvolutionMoment_hasDerivAt n hv)).add
    ((spatialAbelConvolutionMoment_hasDerivAt (n-1) hv).const_mul (n:ℝ))
  apply h.congr_deriv
  simp only [id_eq,one_mul,spatialAbelDensityDerivative,Nat.cast_add,Nat.cast_one,add_tsub_cancel_right]
  cases n with
  | zero => simp [add_comm]
  | succ n =>
    have he : (n+1)-1+1=n+1 := by omega
    simp only [he]
    ring

theorem spatialAbelDensityDerivative_continuousOn (n : ℕ) :
    ContinuousOn (spatialAbelDensityDerivative n) (Ioc (0:ℝ) 1) :=
  (continuousOn_id.mul (spatialAbelConvolutionMoment_continuousOn n)).add
    ((spatialAbelConvolutionMoment_continuousOn (n-1)).const_mul _)

theorem spatialAbelDensityDerivative_log_bound (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v∈Ioc (0:ℝ) 1,
      ‖spatialAbelDensityDerivative n v‖ ≤ C*v^(1/2-(n:ℝ))*(1-log v)^2 := by
  obtain ⟨A,hA,hAn⟩ := spatialAbelConvolutionMoment_log_bound n
  obtain ⟨B,hB,hBn⟩ := spatialAbelConvolutionMoment_log_bound (n-1)
  refine ⟨A+(n:ℝ)*B,by positivity,?_⟩
  intro v hv
  have hP : v*v^(-(n:ℝ)-1/2)=v^(1/2-(n:ℝ)) := by
    rw [show (1/2:ℝ)-(n:ℝ)=1+(-(n:ℝ)-1/2) by ring,rpow_add hv.1,rpow_one]
  have h1 : ‖v*spatialAbelConvolutionMoment n v‖ ≤ A*v^(1/2-(n:ℝ))*(1-log v)^2 := by
    rw [norm_mul,Real.norm_of_nonneg hv.1.le]
    refine (mul_le_mul_of_nonneg_left (hAn v hv) hv.1.le).trans_eq ?_
    rw [show v*(A*v^(-(n:ℝ)-1/2)*(1-log v)^2)=
      A*(v*v^(-(n:ℝ)-1/2))*(1-log v)^2 by ring,hP]
  have h2 : ‖(n:ℝ)*spatialAbelConvolutionMoment (n-1) v‖ ≤
      ((n:ℝ)*B)*v^(1/2-(n:ℝ))*(1-log v)^2 := by
    by_cases hn : n=0
    · simp [hn]
    · have he : -((n-1:ℕ):ℝ)-1/2=1/2-(n:ℝ) := by
        rw [Nat.cast_sub (by omega : 1≤n)]
        push_cast
        ring
      have h := hBn v hv
      rw [he] at h
      rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
  unfold spatialAbelDensityDerivative
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end
end PersymmetricExtremals.Chains.SineContinuum
