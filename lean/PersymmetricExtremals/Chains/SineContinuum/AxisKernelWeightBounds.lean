import PersymmetricExtremals.Chains.SineContinuum.AxisKernelTailIntegrand
import PersymmetricExtremals.Chains.SineContinuum.AxisNomeSmallSign
import PersymmetricExtremals.Chains.SineContinuum.NomeComplementBounds
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineLogBound
import PersymmetricExtremals.Chains.SineContinuum.LegendreQHeineSum

/-! Bounds on the Legendre weights in the two nome coordinates. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

private theorem axisKernel_sigma_le_two {q : ℝ} (hq : 0 ≤ q) (h₀ : q ≤ 1/2) : sigma₁ q ≤ 2 := by
  have hd : 0 < 1-q := by linarith
  exact (sigma₁_upper hq (by linarith)).trans ((inv_le_iff_one_le_mul₀ hd).2 (by linarith))

theorem axisKernel_small_q_range {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    axisEllCutoff ≤ axisEll u ∧ 0 < axisNome u ∧ axisNome u ≤ nomeKernelRadius := by
  have he : axisEllCutoff ≤ axisEll u := by
    rw [← axisEll_axisUB]
    exact axisEll_strictAntiOn.antitoneOn hu axisUB_pos hb
  exact ⟨he,exp_pos _,((axis_small_cutoff_iff hu).1 hb).trans axisEllCutoff_exp_bound.le⟩

theorem axisKernel_small_tau_bounds {q : ℝ} (hq : 0 < q) (hqR : q ≤ nomeKernelRadius) :
    1 ≤ nomeTau q ∧ nomeTau q ≤ 16 := by
  have hq₁ := hqR.trans_lt nomeKernelRadius_mem.2
  have hq' : q ∈ Ioo 0 1 := ⟨hq,hq₁⟩
  have hsL := sigma₁_lower hq.le hq₁
  have hsU := axisKernel_sigma_le_two hq.le (hqR.trans (by norm_num [nomeKernelRadius]))
  have htL : 1 ≤ thetaThreeNome q := by
    rw [thetaThreeNome_series hq']
    have h : 0 ≤ ∑' n : ℕ, q^((n+1)^2) := tsum_nonneg (fun _ => by positivity)
    linarith only [h]
  have htU : thetaThreeNome q ≤ 2 := by
    apply (thetaThree_nome_geometric hq').trans
    apply (div_le_iff₀ (sub_pos.mpr hq₁)).2
    have h := hqR
    norm_num [nomeKernelRadius] at h
    linarith
  have low (x : ℝ) (h : 1 ≤ x) : 1 ≤ x^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 2
  have high (x : ℝ) (h : 1 ≤ x) (h' : x ≤ 2) : x^2 ≤ 4 := by
    have hp := pow_le_pow_left₀ (zero_le_one.trans h) h' 2
    norm_num at hp
    exact hp
  unfold nomeTau
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg (low _ hsL) (low _ htL) zero_le_one (by positivity),
    by simpa only [show (4:ℝ)*4 = 16 by norm_num] using
      mul_le_mul_of_nonneg (high _ hsL hsU) (high _ htL htU) (by positivity) (by positivity)⟩

private theorem axisKernel_small_sinh_bounds {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    8*exp (-(axisEll u/2)) ≤ sinh u ∧ sinh u ≤ 2048*exp (-(axisEll u/2)) := by
  let q := axisNome u
  obtain ⟨_,hq,hqR⟩ := axisKernel_small_q_range hu hb
  have hq' : q ∈ Ioo 0 1 := ⟨hq,hqR.trans_lt nomeKernelRadius_mem.2⟩
  obtain ⟨hτL,hτU⟩ := axisKernel_small_tau_bounds hq hqR
  obtain ⟨hθL,_,hθU⟩ := thetaFourNome_alternating_bounds hq'
  have hθ₀ : (1:ℝ)/2 ≤ thetaFourNome q := by
    norm_num [nomeKernelRadius] at hqR
    linarith only [hθL,hqR]
  have hθ4L : (1:ℝ)/16 ≤ thetaFourNome q^4 := by
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hθ₀ 4
    norm_num at hp ⊢
    exact hp
  have hθ4U : thetaFourNome q^4 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by linarith only [hθ₀]) hθU 4
  have hs := sinh_pos_iff.mpr hu
  have hMode := (div_eq_iff hs.ne').1 (axis_nome_modes hu).2.2.1
  rw [(axis_nome_modes hu).2.1] at hMode
  have hqE : sqrt q = exp (-(axisEll u/2)) := by
    unfold q axisNome
    rw [← exp_half,neg_div]
  rw [← hqE]
  constructor
  · calc
      _ ≤ 8*sqrt q*nomeTau q := le_mul_of_one_le_right (by positivity) hτL
      _ = thetaFourNome q^4*sinh u := hMode
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ4U hs.le
  · have h : (1/16:ℝ)*sinh u ≤ 8*sqrt q*16 := by
      calc
        _ ≤ thetaFourNome q^4*sinh u := mul_le_mul_of_nonneg_right hθ4L hs.le
        _ = 8*sqrt q*nomeTau q := hMode.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hτU (by positivity)
    linarith only [h]

private theorem axisKernel_sinh_le_exp_mul {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    sinh u ≤ exp axisUB*u := by
  have h := add_one_le_exp (-2*u)
  have he : exp (-u) = exp u*exp (-2*u) := by rw [← exp_add]; congr 1; ring
  have h' : 1-exp (-2*u) ≤ 2*u := by linarith only [h]
  calc
    sinh u = exp u*(1-exp (-2*u))/2 := by rw [sinh_eq,he]; ring
    _ ≤ exp u*(2*u)/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h' (exp_pos _).le) (by norm_num)
    _ = exp u*u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) hu.le

theorem axisLegendreW_small_nome_bound (n : ℕ) {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    axisLegendreW n u ≤ 8192*(1+axisUB+1/2)^2*axisEll u^2*exp (-(axisEll u/2)) := by
  let ν := (n:ℝ)+1/2
  let ell := axisEll u
  let c := 1+axisUB+1/2
  have hν : (1/2:ℝ) ≤ ν := by dsimp [ν]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hνu : 0 < ν*u := mul_pos (by linarith only [hν]) hu
  obtain ⟨hShₗ,hShᵤ⟩ := axisKernel_small_sinh_bounds hu hb
  have hEll : 1 ≤ ell := (by linarith only [axisEllCutoff_lower] : (1:ℝ) ≤ axisEllCutoff).trans
    (axisKernel_small_q_range hu hb).1
  have hExpMul : 8 ≤ exp (axisUB+ell/2)*u := by
    have hB := hShₗ.trans (axisKernel_sinh_le_exp_mul hu hb)
    change 8*exp (-(ell/2)) ≤ exp axisUB*u at hB
    have hM := mul_le_mul_of_nonneg_left hB (exp_pos (ell/2)).le
    calc
      8 = exp (ell/2)*(8*exp (-(ell/2))) := by rw [exp_neg]; field_simp [(exp_pos (ell/2)).ne']
      _ ≤ exp (ell/2)*(exp axisUB*u) := hM
      _ = _ := by rw [exp_add]; ring
  have hRatio : 1/(ν*u) ≤ exp (axisUB+ell/2) := by
    apply (div_le_iff₀ hνu).2
    have h := mul_le_mul_of_nonneg_right hν
      (mul_nonneg (exp_pos (axisUB+ell/2)).le hu.le)
    nlinarith only [h,hExpMul]
  have hLog : legendreLogPlus (1/(ν*u)) ≤ axisUB+ell/2 := by
    unfold legendreLogPlus
    refine max_le ?_ (by linarith only [axisUB_pos,hEll])
    simpa only [log_exp] using log_le_log (div_pos one_pos hνu) hRatio
  have hOne : 1+legendreLogPlus (1/(ν*u)) ≤ c*ell := by
    have h := mul_le_mul_of_nonneg_left hEll (show 0 ≤ 1+axisUB by linarith [axisUB_pos])
    dsimp [c]
    nlinarith only [h,hLog]
  have hQ := (realLegendreQ_heine_log_bound n hu).2.2.2
  change realLegendreQ n (cosh u) ≤ 2*(1+legendreLogPlus (1/(ν*u))) at hQ
  have hQ' : realLegendreQ n (cosh u) ≤ 2*(c*ell) := hQ.trans (by linarith only [hOne])
  have hQ2 := pow_le_pow_left₀ (realLegendreQ_cosh_pos n hu).le hQ' 2
  rw [axisLegendreW_formula n hu]
  calc
    _ ≤ 2048*exp (-(ell/2))*(2*(c*ell))^2 :=
      mul_le_mul_of_nonneg hShᵤ hQ2 (sinh_pos_iff.mpr hu).le (by positivity)
    _ = _ := by dsimp [c,ell]; ring

theorem axisLegendreW_exp_bound (n : ℕ) {u : ℝ} (hu : 0 < u) :
    axisLegendreW n u ≤ π*exp (-u) := by
  let ν := (n:ℝ)+1/2
  have hν : (1/2:ℝ) ≤ ν := by dsimp [ν]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hν₀ : 0 < ν := by linarith only [hν]
  have hs := sinh_pos_iff.mpr hu
  have hQ := realLegendreQ_heine_gaussian_bound n hu
  change realLegendreQ n (cosh u) ≤ exp (-ν*u)*sqrt (π/(2*ν*sinh u)) at hQ
  have hQ2 := pow_le_pow_left₀ (realLegendreQ_cosh_pos n hu).le hQ 2
  rw [mul_pow,sq_sqrt (by positivity : 0 ≤ π/(2*ν*sinh u)),← exp_nat_mul] at hQ2
  rw [axisLegendreW_formula n hu]
  calc
    _ ≤ sinh u*(exp ((2:ℝ)*(-ν*u))*(π/(2*ν*sinh u))) := mul_le_mul_of_nonneg_left hQ2 hs.le
    _ = (π/(2*ν))*exp (-(2*ν)*u) := by
      rw [show (2:ℝ)*(-ν*u) = -(2*ν)*u by ring]
      field_simp [hs.ne',hν₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg (div_le_self pi_pos.le (by linarith only [hν]))
      (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hν hu.le]))
      (by positivity) (exp_pos _).le

theorem axisLegendreW_large_nome_bound (n : ℕ) {u : ℝ} (hu : 0 < u) (hb : axisUB ≤ u) :
    axisLegendreW n u ≤ 128*π*exp (-axisTailT u) := by
  let r := axisComplementNome u
  obtain ⟨hr₁,hy,_,_⟩ := axis_complement_cutoff hu hb
  have hr : 0 < r := exp_pos _
  obtain ⟨hPi,_,_,_,_,_,_⟩ := nome_complement_bounds hr hr₁ hy
  have hA : 1 ≤ axisATwo u := by
    rw [(axis_nome_modes hu).2.2.2.2.2.1]
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (19/20:ℝ)) hPi 2
    linarith only [hp]
  have hσ := axisKernel_sigma_le_two hr.le (hr₁.le.trans (by norm_num))
  have hσ₀ : 0 < sigma₁ r := zero_lt_one.trans_le (sigma₁_lower hr.le (hr₁.trans (by norm_num)))
  have hs := sinh_pos_iff.mpr hu
  have hInv : exp (-u) ≤ (2*sinh u)⁻¹ := by
    rw [exp_neg]
    apply (inv_le_inv₀ (exp_pos u) (mul_pos two_pos hs)).2
    rw [sinh_eq]
    linarith only [exp_pos (-u)]
  have hName : (2*sinh u)⁻¹ = 8*r*sigma₁ r^4/axisATwo u := by
    rw [axisTail_sinh_nome hu]
    change (2*(axisATwo u/(16*r*sigma₁ r^4)))⁻¹ = _
    field_simp [(axisA_pos hu).2.ne',hr.ne',hσ₀.ne']
    norm_num
  have hBnd : exp (-u) ≤ 128*r := by
    calc
      _ ≤ 8*r*sigma₁ r^4/axisATwo u := hInv.trans_eq hName
      _ ≤ 8*r*sigma₁ r^4 := div_le_self (by positivity) hA
      _ ≤ 8*r*2^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ₀.le hσ 4) (by positivity)
      _ = _ := by ring
  rw [axisTail_nome_eq]
  exact (axisLegendreW_exp_bound n hu).trans (by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hBnd pi_pos.le)

end

end PersymmetricExtremals.Chains.SineContinuum
