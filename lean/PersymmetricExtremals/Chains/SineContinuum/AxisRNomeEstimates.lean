import PersymmetricExtremals.Chains.SineContinuum.AxisRNomeBoundary

/-! Bounds for the first three real boundary data of R. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set

private theorem bound_mul_abs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg hx hy (abs_nonneg _) ((abs_nonneg _).trans hy)

private theorem bound_sub_abs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x-y| ≤ A+B := by
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add hx (by simpa only [abs_neg] using hy))

private theorem abs_div_pi_le {x A : ℝ} (h : |x| ≤ A) (k : ℕ) : |x/π^k| ≤ A := by
  have hπ : 1 ≤ π := by linarith [pi_gt_d2]
  have hp : (1:ℝ) ≤ π^k := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hπ k
  rw [abs_div,abs_of_nonneg (pow_nonneg pi_pos.le k)]
  exact (div_le_self (abs_nonneg _) hp).trans h

theorem axisR_q_boundary_estimates {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    let a := axisAOne u
    let l := axisEll u
    |axisR u| ≤ a^2*l^2 ∧ |deriv axisR u| ≤ 33*a*l^2 ∧
      |deriv (deriv axisR) u| ≤ 4000*l^2 := by
  let a := axisAOne u
  let ap := deriv axisAOne u
  let app := deriv (deriv axisAOne) u
  let l := axisEll u
  let q := axisNome u
  obtain ⟨he,hq,hqr⟩ := axisKernel_small_q_range hu hb
  have hq' : q ∈ Ioo 0 1 := ⟨hq,hqr.trans_lt nomeKernelRadius_mem.2⟩
  have hτ := (axisKernel_small_tau_bounds hq hqr).1
  have hτ₀ : 0 < nomeTau q := zero_lt_one.trans_le hτ
  have ha : 0 < a := (axisA_pos hu).1
  have hl : 1 ≤ l := (axis_q_boundary_geometry hu hb).1
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hll : l ≤ l^2 := by nlinarith only [mul_le_mul_of_nonneg_right hl hl₀]
  have h1 : 1 ≤ l^2 := hl.trans hll
  have hBase : 0 ≤ l^2-π^2 := (mul_nonneg two_pos.le hl₀).trans (axisEll_square_comparison he)
  have hB : |l^2-π^2| ≤ l^2 := by rw [abs_of_nonneg hBase]; exact sub_le_self _ (sq_nonneg _)
  have hπ : 1 ≤ π := by linarith [pi_gt_d2]
  have hπ₂ : (1:ℝ) ≤ π^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hπ 2
  have hπ₂₀ : 0 < π^2 := pow_pos pi_pos 2
  have hqU : q ≤ 1/72 := hqr
  have hAp₀ : 0 ≤ ap := by
    have he : ap = 1+2*parameterEuler nomeTau q/nomeTau q := (axisAOne_nome_derivative hu).1
    rw [he]
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg two_pos.le (nomeTau_euler_nonneg hq')) hτ₀.le)
  have hAp : |ap| ≤ 64 := by
    have he : ap = nomeChi q/nomeTau q := (axisAOne_nome_derivative hu).2
    rw [abs_of_nonneg hAp₀,he]
    have hden : (1/32:ℝ) ≤ (1-q)^5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ 1-q by linarith only [hqU]) 5
      norm_num at h ⊢
      exact h
    have hc : nomeChi q ≤ 64 := (chi_nome_geometric hq').trans
      ((div_le_iff₀ (pow_pos (sub_pos.mpr hq'.2) 5)).2 (by linarith only [hden,hqU]))
    exact (div_le_iff₀ hτ₀).2 (by linarith only [hc,hτ])
  have hAp₂ : ap^2 ≤ 4096 := by
    have h := pow_le_pow_left₀ (abs_nonneg ap) hAp 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hApp : |a*app| ≤ 2050 := by
    have hθ := thetaFourNome_alternating_bounds hq'
    have hθ₀ : 0 ≤ thetaFourNome q := by linarith only [hθ.1,hqU]
    have hθ₈ : thetaFourNome q^8 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hθ₀ hθ.2.2 8
    have h := congrArg abs (axisA_nome_first_integrals hu).1
    change |2*a*app| = |ap^2-thetaFourNome q^8| at h
    rw [mul_assoc,abs_mul,abs_of_pos two_pos] at h
    have h' := bound_sub_abs (le_refl |ap^2|) (le_refl |thetaFourNome q^8|)
    rw [abs_of_nonneg (sq_nonneg ap),abs_of_nonneg (pow_nonneg hθ₀ 8)] at h'
    linarith only [h,h',hAp₂,hθ₈]
  refine ⟨?_,?_,?_⟩
  · have h := congrArg abs (axisR_nome_forms hu).2.1
    change |4*axisR u| = |a^2*(l^2-π^2)/π^2| at h
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at h
    have h' := abs_div_pi_le (bound_mul_abs (show |a^2| ≤ a^2 by rw [abs_of_nonneg (sq_nonneg a)]) hB) 2
    have h'' := h.trans_le h'
    nlinarith only [h'',abs_nonneg (axisR u)]
  · have h := congrArg abs (axis_q_first_derivatives hu).2
    change |(2*π^2)*deriv axisR u| = |a*(ap*(l^2-π^2)-2*l)| at h
    rw [abs_mul,abs_of_nonneg (mul_nonneg two_pos.le hπ₂₀.le)] at h
    have hv : |2*l| ≤ 2*l^2 := by rw [abs_of_nonneg (mul_nonneg two_pos.le hl₀)]; linarith only [hll]
    have h' := bound_mul_abs (show |a| ≤ a by rw [abs_of_pos ha])
      (bound_sub_abs (bound_mul_abs hAp hB) hv)
    have hLo := mul_le_mul_of_nonneg_right (show 2 ≤ 2*π^2 by linarith only [hπ₂])
      (abs_nonneg (deriv axisR u))
    nlinarith only [h,h',hLo]
  · have h := congrArg abs (axisR_q_second_deriv hu)
    change |(2*π^2)*deriv (deriv axisR) u| = |(ap^2+a*app)*(l^2-π^2)-6*ap*l+4| at h
    rw [abs_mul,abs_of_nonneg (mul_nonneg two_pos.le hπ₂₀.le)] at h
    have hSum : |ap^2+a*app| ≤ 6146 := by
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg ap)]; linarith only [hAp₂,hApp])
    have hSix : |6*ap*l| ≤ 384*l^2 := by
      have hℓ : |l| ≤ l^2 := (abs_of_nonneg hl₀).trans_le hll
      have h' := bound_mul_abs (bound_mul_abs (show |(6:ℝ)| ≤ 6 by norm_num) hAp) hℓ
      nlinarith only [h']
    have h' := (abs_add_le ((ap^2+a*app)*(l^2-π^2)-6*ap*l) (4:ℝ)).trans
      (add_le_add (bound_sub_abs (bound_mul_abs hSum hB) hSix) (le_refl |(4:ℝ)|))
    have hLo := mul_le_mul_of_nonneg_right (show 2 ≤ 2*π^2 by linarith only [hπ₂])
      (abs_nonneg (deriv (deriv axisR) u))
    norm_num at h'
    nlinarith only [h,h',hLo,h1]

theorem axisR_rho_boundary_estimates {u : ℝ} (hu : 0 < u) (hb : axisUB ≤ u) :
    let t := axisTailT u
    |axisR u| ≤ 2*t^4 ∧ |deriv axisR u| ≤ 8*t^4 ∧
      |deriv (deriv axisR) u| ≤ 60*t^4 := by
  let a := axisATwo u
  let ap := deriv axisATwo u
  let app := deriv (deriv axisATwo) u
  let s := axisPeriod u
  let t := axisTailT u
  let r := axisComplementNome u
  let K := s^4-s^2
  let B := 4*s^3-2*s
  let J := 12*s^2-2
  obtain ⟨ht,hst,_,ha₂,_⟩ := axis_rho_boundary_geometry hu hb
  have ha₀ : 0 < a := (axisA_pos hu).2
  have hs : 0 ≤ s := (axisPeriod_pos hu).le
  have hPow (k : ℕ) (hk : k ≤ 4) : s^k ≤ t^4 :=
    (pow_le_pow_left₀ hs hst k).trans (pow_le_pow_right₀ ht hk)
  have hOne : 1 ≤ t^4 := by simpa only [pow_zero] using hPow 0 (by decide)
  have hK : |K| ≤ 2*t^4 := by
    have h := bound_sub_abs (le_refl |s^4|) (le_refl |s^2|)
    rw [abs_of_nonneg (pow_nonneg hs 4),abs_of_nonneg (pow_nonneg hs 2)] at h
    exact h.trans (by linarith only [hPow 4 le_rfl,hPow 2 (by decide)])
  have hB : |B| ≤ 6*t^4 := by
    have h := bound_sub_abs (le_refl |4*s^3|) (le_refl |2*s|)
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*s^3),abs_of_nonneg (mul_nonneg two_pos.le hs)] at h
    have h₁ : s ≤ t^4 := by simpa only [pow_one] using hPow 1 (by decide)
    exact h.trans (by linarith only [h₁,hPow 3 (by decide)])
  have hJ : |J| ≤ 14*t^4 := by
    have h := bound_sub_abs (le_refl |12*s^2|) (le_refl |(2:ℝ)|)
    rw [abs_of_nonneg (by positivity : 0 ≤ 12*s^2),abs_of_pos (show (0:ℝ) < 2 from two_pos)] at h
    exact h.trans (by linarith only [hOne,hPow 2 (by decide)])
  obtain ⟨hr,hy,_,_⟩ := axis_complement_cutoff hu hb
  have hr₀ : 0 < r := exp_pos _
  obtain ⟨hP,_,hP₁₀,hP₁,hP₂₀,hP₂,_⟩ := nome_complement_bounds hr₀ hr hy
  have hAp : |ap| ≤ 1 := by
    have hA : ap = nomePiOne r/nomePi r := (axisATwo_nome_derivative hu).1
    have hPpos : 0 < nomePi r := nomePi_pos hu
    rw [hA,abs_of_nonneg (div_nonneg hP₁₀.le hPpos.le)]
    apply (div_le_one hPpos).2
    change r^2 < 1/96 at hy
    linarith only [hP,hP₁,hy]
  have hApp : |app| ≤ 16 := by
    have hA : app = nomePiTwo r/nomePi r^4 := (axisATwo_nome_derivative hu).2
    have hPpos : 0 < nomePi r := nomePi_pos hu
    have hDen : (1/16:ℝ) ≤ nomePi r^4 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) (show 1/2 ≤ nomePi r by linarith only [hP]) 4
      norm_num at h ⊢
      exact h
    have hP₂₁ : |nomePiTwo r| ≤ 1 := by
      rw [abs_of_nonpos (neg_nonneg.mp hP₂₀.le)]
      change r^2 < 1/96 at hy
      linarith only [hP₂,hy]
    rw [hA,abs_div,abs_of_nonneg (pow_nonneg hPpos.le 4)]
    exact (div_le_iff₀ (pow_pos hPpos 4)).2 (by linarith only [hP₂₁,hDen])
  have hA : |a| ≤ 2 := (abs_of_pos ha₀).trans_le ha₂
  have hAhalf : |a/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
    linarith only [hA]
  have hAphalf : |ap/2| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
    linarith only [hAp]
  have hBracket : |ap*K+B/π| ≤ 8*t^4 := by
    have h' : |B/π| ≤ 6*t^4 := by simpa only [pow_one] using abs_div_pi_le hB 1
    have h := (abs_add_le (ap*K) (B/π)).trans (add_le_add (bound_mul_abs hAp hK) h')
    linarith only [h]
  refine ⟨?_,?_,?_⟩
  · have h := (axisR_nome_forms hu).2.2
    have he : 4*axisR u = -(a^2*K) := by dsimp [K,a,s]; linear_combination h
    have hv : |a^2| ≤ 4 := by
      rw [abs_pow,sq_abs]
      have h' := pow_le_pow_left₀ (abs_nonneg a) hA 2
      norm_num at h'
      exact h'
    have h' := congrArg abs he
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_neg] at h'
    exact (le_of_mul_le_mul_left (by
      have h'' := h'.trans_le (bound_mul_abs hv hK)
      nlinarith only [h'']) (show 0 < (4:ℝ) by norm_num))
  · have h : -deriv axisR u = a/2*(ap*K+B/π) := by
      rw [axisR_neg_derivative_formula hu]
      dsimp [a,ap,K,B,s]
      ring
    rw [← abs_neg (deriv axisR u),h]
    simpa only [one_mul] using bound_mul_abs hAhalf hBracket
  · have h : -deriv (deriv axisR) u = ap/2*(ap*K+B/π)+a*app/2*K+ap*B/π+J/π^2 :=
      axisR_rho_second_deriv hu
    rw [← abs_neg (deriv (deriv axisR) u),h]
    have hAApp : |a*app/2| ≤ 16 := by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
      have h' := bound_mul_abs hA hApp
      linarith only [h']
    have hApB : |ap*B/π| ≤ 6*t^4 := by
      simpa only [one_mul,pow_one] using abs_div_pi_le (bound_mul_abs hAp hB) 1
    have hT₁ := bound_mul_abs hAphalf hBracket
    have hT₂ := bound_mul_abs hAApp hK
    have hT₄ := abs_div_pi_le hJ 2
    have hL := (abs_add_le (ap/2*(ap*K+B/π)) (a*app/2*K)).trans (add_le_add hT₁ hT₂)
    have hM := (abs_add_le (ap/2*(ap*K+B/π)+a*app/2*K) (ap*B/π)).trans (add_le_add hL hApB)
    have hU := (abs_add_le (ap/2*(ap*K+B/π)+a*app/2*K+ap*B/π) (J/π^2)).trans (add_le_add hM hT₄)
    nlinarith only [hU,show 0 ≤ t^4 by positivity]

end

end PersymmetricExtremals.Chains.SineContinuum
