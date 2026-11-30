import PersymmetricExtremals.Chains.SineContinuum.ComplexEllipticCutKernels
import PersymmetricExtremals.Chains.SineContinuum.EllipticLogarithmicMajorant

namespace PersymmetricExtremals.Chains.SineContinuum

open MeasureTheory Filter Complex Set
open scoped Interval Topology

noncomputable section

private theorem elliptic_norm_le_weight_integral (z : ℂ) {weight : ℝ → ℝ}
    (hi : IntegrableOn weight (Ioo (0:ℝ) 1))
    (hb : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ‖complexEllipticBetaKernel z t‖≤weight t) :
    ‖complexEllipticF z‖≤Real.pi⁻¹*(∫ t in Ioo (0:ℝ) 1, weight t) := by
  have hK : IntegrableOn (complexEllipticBetaKernel z) (Ioo (0:ℝ) 1) :=
    hi.mono' (complexEllipticBetaKernel_measurable z).aestronglyMeasurable hb
  rw [complexEllipticF_beta,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans (integral_mono_ae hK.norm hi hb))
    (inv_nonneg.mpr Real.pi_pos.le)

private theorem elliptic_sqrt_shift_bound {z : ℂ} {r c t : ℝ} (hc : 0<c) (ht : t≠r)
    (hR : c*|t-r|≤‖1-z*(t:ℂ)‖) :
    ‖complexEllipticBetaKernel z t‖≤
      (Real.sqrt c)⁻¹*ellipticLogMajorantKernel r t := by
  have hP : 0 < |t-r| := abs_pos.mpr (sub_ne_zero.mpr ht)
  have h := inv_anti₀ (Real.sqrt_pos_of_pos (mul_pos hc hP)) (Real.sqrt_le_sqrt hR)
  rw [complexEllipticBetaKernel_norm,ellipticLogMajorantKernel]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.sqrt_mul hc.le,mul_inv]
  ring

theorem complexEllipticF_norm_near_zero {z : ℂ} (hz : ‖z‖≤1/2) :
    ‖complexEllipticF z‖≤2 := by
  obtain ⟨hB,hI⟩ := profileAbel_arcsine_normalization
    (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  have h := elliptic_norm_le_weight_integral z (hB.const_mul (2:ℝ)) ?_
  · rwa [integral_const_mul,hI,← mul_assoc,mul_comm Real.pi⁻¹ 2,mul_assoc,
      inv_mul_cancel₀ Real.pi_ne_zero,mul_one] at h
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1))] with t ht
  have hN : (1/2:ℝ)≤‖1-z*(t:ℂ)‖ := by
    have h := norm_sub_norm_le (1:ℂ) (z*(t:ℂ))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1] at h
    linarith [mul_le_of_le_one_right (norm_nonneg z) ht.2.le]
  have hS : (1/2:ℝ)≤Real.sqrt ‖1-z*(t:ℂ)‖ := by
    have h := Real.sqrt_le_sqrt hN
    have h₀ := Real.sq_sqrt (by norm_num : 0≤(1/2:ℝ))
    nlinarith [Real.sqrt_nonneg (1/2)]
  have hI := inv_anti₀ (by norm_num : 0<(1/2:ℝ)) hS
  norm_num at hI
  rw [complexEllipticBetaKernel_norm]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)

private theorem euler_ae_ne (r : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), t≠r :=
  by
    rw [ae_iff]
    simp

theorem complexEllipticF_norm_large :
    ∃ C>0, ∀ z : ℂ, 4≤‖z‖ →
      ‖complexEllipticF z‖≤C*(1+Real.log ‖z‖)/Real.sqrt ‖z‖ := by
  obtain ⟨C,hC,hJ⟩ := ellipticLogMajorantKernel_bound
  refine ⟨Real.pi⁻¹*C,by positivity,?_⟩
  intro z hz
  let x := ‖z‖
  let r := x⁻¹
  have hX : 0<x := by dsimp [x]; linarith
  have hX₁ : 1≤x := by dsimp [x]; linarith
  have hr : r∈Ioc (0:ℝ) (1/4) := ⟨inv_pos.mpr hX,
    (inv_anti₀ (by norm_num : (0:ℝ)<4) hz).trans_eq (by norm_num)⟩
  have hB : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖complexEllipticBetaKernel z t‖ ≤ (Real.sqrt x)⁻¹*ellipticLogMajorantKernel r t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1)),
      euler_ae_ne r] with t ht htr
    apply elliptic_sqrt_shift_bound hX htr
    have hNorm := abs_norm_sub_norm_le (z*(t:ℂ)) 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,norm_one,norm_sub_rev] at hNorm
    have he : x*(t-r)=x*t-1 := by rw [mul_sub,mul_inv_cancel₀ hX.ne']
    calc
      _ = |x*(t-r)| := by rw [abs_mul,abs_of_pos hX]
      _ ≤ _ := by rwa [he]
  have hi := elliptic_norm_le_weight_integral z
    ((ellipticLogMajorantKernel_integrable hr).const_mul ((Real.sqrt x)⁻¹)) hB
  rw [integral_const_mul] at hi
  refine hi.trans ?_
  have hc := mul_le_mul_of_nonneg_left (hJ r hr) (inv_nonneg.mpr (Real.sqrt_nonneg x))
  have hc' := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr Real.pi_pos.le)
  have hlog : |Real.log r|=Real.log x := by
    unfold r
    rw [Real.log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg hX₁)]
  rw [hlog] at hc'
  exact hc'.trans_eq (by dsimp [x]; ring)

private theorem majorant_reflection_integrable {r : ℝ} (hr : r∈Ioc (0:ℝ) (1/4)) :
    IntegrableOn (fun t => ellipticLogMajorantKernel r (1-t)) (Ioo (0:ℝ) 1) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (ellipticLogMajorantKernel_integrable hr)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
  simpa only [sub_self,sub_zero] using (h.comp_sub_left 1).symm

private theorem elliptic_log_majorant_reflection (r : ℝ) :
    (∫ t in Ioo (0:ℝ) 1, ellipticLogMajorantKernel r (1-t)) =
      ∫ t in Ioo (0:ℝ) 1, ellipticLogMajorantKernel r t := by
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem complexEllipticF_norm_near_one :
    ∃ C>0, ∀ z : ℂ, 0<‖1-z‖ → ‖1-z‖≤1/3 →
      ‖complexEllipticF z‖≤C*(1+|Real.log ‖1-z‖|) := by
  obtain ⟨C,hC,hJ⟩ := ellipticLogMajorantKernel_bound
  refine ⟨2*Real.pi⁻¹*C,by positivity,?_⟩
  intro z hδ₀ hδ₁
  let δ := ‖1-z‖
  let c := 1+δ
  let r := δ/c
  have hc : 0<c := by dsimp [c,δ]; positivity
  have hr : r∈Ioc (0:ℝ) (1/4) := ⟨div_pos hδ₀ hc,
    (div_le_iff₀ hc).2 (by dsimp [c,δ]; linarith)⟩
  have hr' : 1-r=1/c := by dsimp [r,c]; field_simp [show 1+δ≠0 by exact hc.ne']; ring
  have hB : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖complexEllipticBetaKernel z t‖ ≤ (Real.sqrt c)⁻¹*ellipticLogMajorantKernel r (1-t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=1)),
      euler_ae_ne (1-r)] with t ht hn
    have hN := abs_norm_sub_norm_le ((1-z)*(t:ℂ)) (-((1-t:ℝ):ℂ))
    have hEt : (1-z)*(t:ℂ)-(-((1-t:ℝ):ℂ))=1-z*(t:ℂ) := by push_cast; ring
    rw [hEt,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht.1,abs_of_pos (sub_pos.mpr ht.2)] at hN
    have hF : c*(t-(1-r))=δ*t-(1-t) := by
      rw [hr']
      calc
        c*(t-1/c) = c*t-1 := by rw [mul_sub,mul_one_div,div_self hc.ne']
        _ = _ := by dsimp [c]; ring
    have hR : c*|t-(1-r)|≤‖1-z*(t:ℂ)‖ := by
      calc
        _ = |c*(t-(1-r))| := by rw [abs_mul,abs_of_pos hc]
        _ ≤ _ := by rwa [hF]
    apply (elliptic_sqrt_shift_bound hc hn hR).trans_eq
    have hfg : ellipticLogMajorantKernel (1-r) t=ellipticLogMajorantKernel r (1-t) := by
      unfold ellipticLogMajorantKernel
      rw [show (1-t)*(1-(1-t))=t*(1-t) by ring,show 1-t-r=-(t-(1-r)) by ring,abs_neg]
    rw [hfg]
  have h := elliptic_norm_le_weight_integral z ((majorant_reflection_integrable hr).const_mul _) hB
  rw [integral_const_mul,elliptic_log_majorant_reflection] at h
  have hS : (Real.sqrt c)⁻¹≤1 := by
    apply (inv_le_one₀ (Real.sqrt_pos_of_pos hc)).2
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg _))
  have hj0 : 0≤(∫ t in Ioo (0:ℝ) 1, ellipticLogMajorantKernel r t) := by
    apply integral_nonneg
    intro t
    unfold ellipticLogMajorantKernel
    positivity
  have hlog : |Real.log r|≤|Real.log δ|+1 := by
    have hδlog : Real.log δ≤0 := Real.log_nonpos hδ₀.le (hδ₁.trans (by norm_num))
    rw [abs_of_nonpos (Real.log_nonpos hr.1.le (hr.2.trans (by norm_num))),
      abs_of_nonpos hδlog,Real.log_div (show δ≠0 from hδ₀.ne') hc.ne']
    have hclog := Real.log_le_sub_one_of_pos hc
    dsimp [c] at hclog
    linarith
  calc
    _ ≤ Real.pi⁻¹*(∫ t in Ioo (0:ℝ) 1, ellipticLogMajorantKernel r t) :=
      h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hj0 hS) (by positivity))
    _ ≤ Real.pi⁻¹*(C*(1+|Real.log r|)) :=
      mul_le_mul_of_nonneg_left (hJ r hr) (by positivity)
    _ ≤ Real.pi⁻¹*(C*(2*(1+|Real.log δ|))) := by
      gcongr
      linarith [abs_nonneg (Real.log δ)]
    _ = _ := by dsimp [δ]; ring

end
end PersymmetricExtremals.Chains.SineContinuum
