import PersymmetricExtremals.Chains.SineContinuum.ShiftedLegendreCutoff

namespace PersymmetricExtremals.Chains.SineContinuum

open Real MeasureTheory Set
open scoped Interval
noncomputable section

/-- Split the Legendre pairing at the square inverse frequency. The local
  and remote flux estimates both give the inverse-frequency logarithmic rate. -/
theorem shiftedLegendre_log_cutoff {G H F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hG : ContinuousOn G (Ioc (0:ℝ) 1)) (hH : ContinuousOn H (Ioc (0:ℝ) 1))
    (hG' : ∀ v ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ G v)
    (hH' : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivAt H (F v) v)
    (hFlux : ∀ v ∈ Ioo (0:ℝ) 1, H v=v*(1-v)*deriv G v)
    (hH1 : H 1=0) (hGI : IntervalIntegrable G volume 0 1)
    (hFin : ∀ e ∈ Ioo (0:ℝ) 1, IntervalIntegrable F volume e 1)
    (hsmall : ∀ e ∈ Ioo (0:ℝ) 1, (∫ v in (0:ℝ)..e, |G v|) ≤ C*sqrt e*(1-log e)^2)
    (hboundary : ∀ e ∈ Ioo (0:ℝ) 1, e*|G e| ≤ C*sqrt e*(1-log e)^2)
    (hlarge : ∀ e ∈ Ioo (0:ℝ) 1,
      |H e| + (∫ v in e..1, |F v|) ≤ C/sqrt e*(1-log e)^2)
    {j : ℕ} (hj : 1≤j) :
    |∫ v in (0:ℝ)..1, G v*legendreValue j v| ≤
      (20*C)*(1+log (profileFrequency j))^2/profileFrequency j := by
  let L := legendreValue j
  let ν := profileFrequency j
  let M : ℝ := (j:ℝ)*(j+1)
  let e : ℝ := 1/ν^2
  let l := 1+log ν
  let W := (1-log e)^2
  have hjR : (1:ℝ)≤(j:ℝ) := by exact_mod_cast hj
  have hν : 1<ν := by unfold ν profileFrequency; linarith only [hjR]
  have hν₀ : 0<ν := zero_lt_one.trans hν
  have hm : 0<M := by unfold M; positivity
  have he : e ∈ Ioo (0:ℝ) 1 := ⟨by unfold e; positivity,
    (div_lt_one (sq_pos_of_pos hν₀)).2 (by nlinarith only [hν,sq_nonneg (ν-1)])⟩
  have hR : sqrt e=1/ν := by unfold e; rw [sqrt_div zero_le_one,sqrt_one,sqrt_sq hν₀.le]
  have hlog : log e=-2*log ν := by unfold e; rw [one_div,log_inv,log_pow]; ring
  have hw : W ≤ 4*l^2 := by
    have hlog₀ := log_nonneg hν.le
    have hs : 0≤1-log e := by rw [hlog]; linarith only [hlog₀]
    have hl : 1-log e≤2*l := by unfold l; rw [hlog]; linarith
    exact (pow_le_pow_left₀ hs hl 2).trans_eq (by ring)
  have hM : ν^2≤2*M := by
    unfold ν profileFrequency M
    nlinarith only [hjR,sq_nonneg ((j:ℝ)-1)]
  have hM' : ν≤2*M/ν := (le_div_iff₀ hν₀).2 (by simpa only [pow_two] using hM)
  have hL : Continuous L := (shifted j).continuous
  have hI : IntervalIntegrable (fun v => G v*L v) volume 0 1 := hGI.mul_continuousOn hL.continuousOn
  have hI₀ : IntervalIntegrable (fun v => G v*L v) volume 0 e := by
    apply hI.mono_set
    rw [uIcc_of_le he.1.le,uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Icc_subset_Icc_right he.2.le
  have hI₁ : IntervalIntegrable (fun v => G v*L v) volume e 1 := by
    apply hI.mono_set
    rw [uIcc_of_le he.2.le,uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Icc_subset_Icc_left he.1.le
  have hJ₀ : |∫ v in (0:ℝ)..e, G v*L v| ≤C*(1/ν)*W := by
    calc
      _ ≤ ∫ v in (0:ℝ)..e, |G v*L v| := intervalIntegral.abs_integral_le_integral_abs he.1.le
      _ ≤ ∫ v in (0:ℝ)..e, |G v| := by
        refine intervalIntegral.integral_mono_on he.1.le hI₀.abs
          (hGI.abs.mono_set (by rw [uIcc_of_le he.1.le,uIcc_of_le (by norm_num : (0:ℝ)≤1)]; exact Icc_subset_Icc_right he.2.le)) ?_
        intro v hv
        rw [abs_mul]
        apply mul_le_of_le_one_right (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        exact spatialNormal_legendre_norm_le_one j ⟨hv.1,hv.2.trans he.2.le⟩
      _ ≤ _ := by
        have h := hsmall e he
        rw [hR] at h
        exact h
  have hsubset : Icc e 1 ⊆ Ioc (0:ℝ) 1 := fun _ hv => ⟨he.1.trans_le hv.1,hv.2⟩
  have hsub : Ioo e 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_left he.1.le
  have hJ := shiftedLegendre_cutoff_bound j he (hG.mono hsubset) (hH.mono hsubset)
    (fun v hv => hG' v (hsub hv)) (fun v hv => hH' v (hsub hv))
    (fun v hv => hFlux v (hsub hv)) hH1 (hFin e he)
  have hBB : e*|G e| ≤ C*(1/ν)*W := by
    have h := hboundary e he
    rw [hR] at h
    exact h
  have hRR : |H e| + (∫ v in e..1, |F v|) ≤ 2*M*(C*(1/ν)*W) := by
    have hh := hlarge e he
    rw [hR] at hh
    calc
      _ ≤ C/(1/ν)*W := hh
      _ = C*ν*W := by rw [one_div,div_inv_eq_mul]
      _ ≤ C*(2*M/ν)*W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM' hC) (by unfold W; positivity)
      _ = _ := by ring
  have hJ₁ : |∫ v in e..1, G v*L v| ≤ 4*(C*(1/ν)*W) := by
    apply le_of_mul_le_mul_left ?_ hm
    refine hJ.trans ?_
    change (2*M)*e*|G e| +|H e| +(∫ v in e..1, |F v|) ≤ _
    calc
      _ = (2*M)*(e*|G e|)+(|H e| +(∫ v in e..1, |F v|)) := by ring
      _ ≤ (2*M)*(C*(1/ν)*W)+2*M*(C*(1/ν)*W) :=
        add_le_add (mul_le_mul_of_nonneg_left hBB (by positivity)) hRR
      _ = _ := by ring
  have hSplit := intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁
  change |∫ v in (0:ℝ)..1, G v*L v| ≤(20*C)*l^2/ν
  rw [← hSplit]
  calc
    _ ≤ |∫ v in (0:ℝ)..e, G v*L v| +|∫ v in e..1, G v*L v| := abs_add_le _ _
    _ ≤ C*(1/ν)*W+4*(C*(1/ν)*W) := add_le_add hJ₀ hJ₁
    _ = (5*C)*(1/ν)*W := by ring
    _ ≤ (5*C)*(1/ν)*(4*l^2) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

end
end PersymmetricExtremals.Chains.SineContinuum
