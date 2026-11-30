import PersymmetricExtremals.Chains.SineContinuum.AxisNomeSmallSupport
import PersymmetricExtremals.Chains.SineContinuum.NomeKernelBounds

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter PowerSeries
open scoped Topology

def axisXi (u : ℝ) : ℝ := max (axisXiOne u) (axisXiZero u)

theorem axisXi_eq_zero_add (u : ℝ) :
    axisXi u = axisXiZero u + 2 * max (deriv axisR u) 0 := by
  unfold axisXi axisXiOne
  by_cases h : 0 ≤ deriv axisR u
  · rw [max_eq_left (by linarith), max_eq_left h]
  · rw [max_eq_right (by linarith [le_of_not_ge h]), max_eq_right (le_of_not_ge h)]
    ring

/-- The numerator on the q-side, written as a function of the logarithmic nome. -/
def axisNomeNumerator (ell : ℝ) : ℝ :=
  let q := exp (-ell)
  (ell^2 - π^2) * nomeKernelC q - ell * nomeKernelE q + 24 * nomeKernelP q

def axisNomeNumeratorConstant (ell : ℝ) : ℝ := (ell-6)^2-12-π^2

def axisEllRootBound : ℝ := 6 + sqrt (12+π^2)

theorem axisEllRootBound_gt : 21/2 < axisEllRootBound := by
  unfold axisEllRootBound
  have h : (9/2 : ℝ) < sqrt (12+π^2) := by
    apply (lt_sqrt (by norm_num)).2
    nlinarith [pi_gt_d2]
  linarith

theorem axisEllCutoff_lt_rootBound : axisEllCutoff < axisEllRootBound := by
  unfold axisEllCutoff
  have h : sqrt (1+π^2) < 4 := by
    apply (sqrt_lt' (by norm_num)).2
    nlinarith [pi_pos, pi_lt_d2]
  linarith [axisEllRootBound_gt]

theorem axisXi_eq_one_to_uB {u : ℝ} (hu : 0 < u) (hb : u ≤ axisUB) :
    axisXi u = axisXiOne u := by
  apply max_eq_left
  unfold axisXiOne
  linarith [axisR_nonneg_to_uB hu hb]

theorem axisNomeNumerator_eq {u : ℝ} (hu : 0 < u) :
    -4*π^2*axisAOne u*nomeTau (axisNome u)^3*axisXiOne u =
      axisNomeNumerator (axisEll u) :=
  axisXiOne_nome_reweighted hu

theorem axisNomeNumerator_comparison {ell : ℝ} (hb : axisEllCutoff ≤ ell) :
    axisNomeNumerator ell - axisNomeNumeratorConstant ell ≤
      40*exp (-ell)*(15-4*ell) := by
  let q := exp (-ell)
  have hq : 0 < q := exp_pos _
  have hq₀ : q ≤ nomeKernelRadius :=
    (exp_le_exp.mpr (neg_le_neg hb)).trans axisEllCutoff_exp_bound.le
  have hpos : 0 < ell := axisEllCutoff_pos.trans_le hb
  have hbase := axisEll_square_comparison hb
  have hnonneg : 0 ≤ ell^2-π^2 := le_trans (by positivity : 0 ≤ 2*ell) hbase
  obtain ⟨hc, he, hp⟩ := nomeKernel_value_bounds hq hq₀
  have hc' := mul_le_mul_of_nonneg_left hc hnonneg
  have he' := mul_le_mul_of_nonneg_left he hpos.le
  have hq' := mul_le_mul_of_nonneg_right hbase hq.le
  change (ell^2-π^2)*nomeKernelC q-ell*nomeKernelE q+24*nomeKernelP q -
    axisNomeNumeratorConstant ell ≤ 40*q*(15-4*ell)
  unfold axisNomeNumeratorConstant
  nlinarith only [hc', he', hp, hq']

theorem axisNomeNumerator_negative_on_middle {ell : ℝ}
    (hb : axisEllCutoff ≤ ell) (hs : ell ≤ axisEllRootBound) :
    axisNomeNumerator ell < 0 := by
  have h₀ := axisNomeNumerator_comparison hb
  have hpos : 15-4*ell < 0 := by linarith [axisEllCutoff_lower]
  have hstrict : 40*exp (-ell)*(15-4*ell) < 0 := mul_neg_of_pos_of_neg (by positivity) hpos
  have hs' := sq_sqrt (show 0 ≤ 12+π^2 by positivity)
  have hv : 9/2 < sqrt (12+π^2) := by
    apply (lt_sqrt (by norm_num)).2
    nlinarith [pi_gt_d2]
  have hA : 0 ≤ sqrt (12+π^2)+(ell-6) := by linarith [axisEllCutoff_lower]
  have hB : 0 ≤ sqrt (12+π^2)-(ell-6) := by linarith [show ell ≤ 6+sqrt (12+π^2) from hs]
  have hpoly : axisNomeNumeratorConstant ell ≤ 0 := by
    unfold axisNomeNumeratorConstant
    nlinarith only [mul_nonneg hA hB, hs']
  linarith

private theorem nome_differentiable {f : PowerSeries ℝ} (hf : PolynomialCoefficientBound f)
    {a : ℝ → ℝ} (he : ∀ q ∈ Ioo (0:ℝ) 1, nomeSeriesEval f q = a q)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : DifferentiableAt ℝ a q := by
  obtain ⟨b, hb, d, hf⟩ := hf
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq.1.le] using hq.2
  have hd : DifferentiableAt ℝ (nomeSeriesEval f) q :=
    (scalarPowerSeries_hasDerivAt (fun n => coeff n f) b d hb hf hnorm).differentiableAt
  have hE : a =ᶠ[𝓝 q] nomeSeriesEval f :=
    (show ∀ᶠ t in 𝓝 q, t ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hq.1 hq.2).mono
      fun _ ht => (he _ ht).symm
  exact hd.congr_of_eventuallyEq hE

theorem axisNomeNumerator_hasDerivAt {ell : ℝ} (he : 0 < ell) :
    let q := exp (-ell)
    HasDerivAt axisNomeNumerator
      (2*ell*nomeKernelC q - (ell^2-π^2)*parameterEuler nomeKernelC q -
        nomeKernelE q+ell*parameterEuler nomeKernelE q-24*parameterEuler nomeKernelP q) ell := by
  have hq : exp (-ell) ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos he)⟩
  have hqD : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-ell)) ell := by
    have h := (hasDerivAt_id ell).neg.exp
    change HasDerivAt (fun t : ℝ => exp (-t)) (exp (-ell) * (-1)) ell at h
    simpa only [mul_neg_one] using h
  have hc := (nome_differentiable kernelCSeries_bound (fun _ => nomeKernelCSeries_eval) hq).hasDerivAt.comp ell hqD
  have hd := (nome_differentiable kernelESeries_bound (fun _ => nomeKernelESeries_eval) hq).hasDerivAt.comp ell hqD
  have hp := (nome_differentiable kernelPSeries_bound (fun _ => nomeKernelPSeries_eval) hq).hasDerivAt.comp ell hqD
  have H := ((((hasDerivAt_id ell).pow 2).sub_const (π^2)).mul hc).sub
    ((hasDerivAt_id ell).mul hd) |>.add (hp.const_mul 24)
  change HasDerivAt axisNomeNumerator _ ell at H
  apply H.congr_deriv
  unfold parameterEuler
  norm_num [Function.comp_apply, Pi.pow_apply]
  ring

private theorem exponential_at_root_test : 33350 < exp (21/2) := by
  apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21/2) 16)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

theorem nome_at_root_test : exp (-(21/2)) < 8/266800 := by
  rw [exp_neg, show 8/266800 = (33350:ℝ)⁻¹ by norm_num]
  exact (inv_lt_inv₀ (exp_pos _) (by norm_num)).2 exponential_at_root_test

theorem nome_derivative_error_antitone :
    AntitoneOn (fun x : ℝ => exp (-x)*(x^2+3*x+25)) (Ici 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => exp (-t)*(t^2+3*t+25))
      (-exp (-x)*(x^2+x+22)) x := by
    have h₁ : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x := by
      have h := (hasDerivAt_id x).neg.exp
      change HasDerivAt (fun t : ℝ => exp (-t)) (exp (-x) * (-1)) x at h
      simpa only [mul_neg_one] using h
    have H := h₁.mul ((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 3)).add_const 25)
    refine H.congr_deriv ?_
    norm_num [Pi.pow_apply]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x).deriv]
  rw [interior_Ici] at hx
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_nonneg _))
    (by have hx' : 0 ≤ x := hx.le; positivity)

theorem axisNomeNumerator_deriv_lower {ell : ℝ} (hs : axisEllRootBound ≤ ell) :
    1 < 2*ell-12-1600*exp (-ell)*(ell^2+3*ell+25) ∧
    2*ell-12-1600*exp (-ell)*(ell^2+3*ell+25) ≤ deriv axisNomeNumerator ell := by
  let q := exp (-ell)
  have hq : 0 < q := exp_pos _
  have hell : 21/2 ≤ ell := axisEllRootBound_gt.le.trans hs
  have hb := axisEllCutoff_lt_rootBound.le.trans hs
  have hpos : 0 < ell := axisEllCutoff_pos.trans_le hb
  have hq2 : q ≤ nomeKernelRadius/2 := by
    have h := (exp_le_exp.mpr (neg_le_neg hell)).trans_lt nome_at_root_test
    exact h.le.trans (by norm_num [nomeKernelRadius])
  have herror := nome_derivative_error_antitone (show (21/2:ℝ) ∈ Ici 0 from by norm_num)
    (show ell ∈ Ici 0 from hpos.le) hell
  norm_num at herror
  obtain ⟨hc, he, hdc, hde, hdp⟩ := nomeKernel_first_bounds hq hq2
  have hc' := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hc) (show 0 ≤ 2*ell by positivity)
  have he' := le_of_abs_le he
  have hdC := mul_le_mul_of_nonneg_left (le_of_abs_le hdc)
    (show 0 ≤ ell^2-π^2 from le_trans (by positivity : 0 ≤ 2*ell) (axisEll_square_comparison hb))
  have hdE := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hde) hpos.le
  have hdP := le_of_abs_le hdp
  have hpiq : 0 ≤ π^2*q := by positivity
  refine ⟨?_,?_⟩
  · have heval := nome_at_root_test
    rw [mul_assoc]
    nlinarith only [herror, hell, heval]
  · rw [(axisNomeNumerator_hasDerivAt hpos).deriv]
    change 2*ell-12-1600*q*(ell^2+3*ell+25) ≤ _
    nlinarith only [hc', he', hdC, hdE, hdP, hpiq]

theorem axisNomeNumerator_growth {x y : ℝ} (hx : axisEllRootBound ≤ x)
    (hy : axisEllRootBound ≤ y) (hxy : x ≤ y) :
    y-x ≤ axisNomeNumerator y-axisNomeNumerator x := by
  have hPos (t : ℝ) (ht : t ∈ Ici axisEllRootBound) : 0 < t := by
    have ht' : axisEllRootBound ≤ t := ht
    linarith [axisEllRootBound_gt]
  have hcont : ContinuousOn axisNomeNumerator (Ici axisEllRootBound) :=
    fun t ht => (axisNomeNumerator_hasDerivAt (hPos t ht)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ axisNomeNumerator (interior (Ici axisEllRootBound)) :=
    fun t ht => (axisNomeNumerator_hasDerivAt (hPos t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hb : ∀ t ∈ interior (Ici axisEllRootBound), 1 ≤ deriv axisNomeNumerator t := fun t ht =>
    let hm := axisNomeNumerator_deriv_lower (interior_subset ht)
    (hm.1.trans_le hm.2).le
  simpa only [one_mul] using (convex_Ici axisEllRootBound).mul_sub_le_image_sub_of_le_deriv
    hcont hdiff hb x hx y hy hxy

theorem axisNomeNumerator_tendsto : Tendsto axisNomeNumerator atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop
    (max axisEllRootBound (axisEllRootBound + b - axisNomeNumerator axisEllRootBound))] with x hx
  have h₁ := (le_max_left _ _).trans hx
  have h₂ := (le_max_right _ _).trans hx
  have h₃ := axisNomeNumerator_growth (x := axisEllRootBound) (y := x) le_rfl h₁ h₁
  linarith

theorem axisNomeNumerator_root :
    ∃ ell₁ > axisEllRootBound, axisNomeNumerator ell₁ = 0 ∧
      (∀ ell ≥ axisEllCutoff, ell < ell₁ → axisNomeNumerator ell < 0) ∧
      (∀ ell > ell₁, 0 < axisNomeNumerator ell) := by
  let b := axisEllRootBound
  have hb : axisNomeNumerator b < 0 := axisNomeNumerator_negative_on_middle
    axisEllCutoff_lt_rootBound.le le_rfl
  let R := b + 1 - axisNomeNumerator b
  have hR : b < R := by dsimp [R]; linarith
  have hRg : 0 < axisNomeNumerator R := by
    have hg := axisNomeNumerator_growth (x := b) (y := R) le_rfl hR.le hR.le
    dsimp [R] at hg
    linarith
  have hh : ContinuousOn axisNomeNumerator (Icc b R) := fun t ht =>
    (axisNomeNumerator_hasDerivAt (show 0<t from by have z : b ≤ t := ht.1; linarith [axisEllRootBound_gt])).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr₀⟩ := (intermediate_value_Icc hR.le hh) (show
    0 ∈ Icc (axisNomeNumerator b) (axisNomeNumerator R) from ⟨hb.le, hRg.le⟩)
  have hbr : b < r := lt_of_le_of_ne hr.1 (by intro h; rw [← h] at hr₀; linarith)
  refine ⟨r,hbr,hr₀,?_,?_⟩
  · intro t ht htr
    by_cases h : t ≤ b
    · exact axisNomeNumerator_negative_on_middle ht h
    · have h' : b ≤ t := le_of_lt (lt_of_not_ge h)
      have hg := axisNomeNumerator_growth h' hbr.le htr.le
      linarith
  · intro t hrt
    have hg := axisNomeNumerator_growth hbr.le (hbr.le.trans hrt.le) hrt.le
    linarith

theorem axisXi_small_sign :
    ∃ u₁ ∈ Ioo 0 axisUB, axisXi u₁ = 0 ∧
      (∀ u ∈ Ioo 0 u₁, axisXi u < 0) ∧
      (∀ u ∈ Ioc u₁ axisUB, 0 < axisXi u) := by
  obtain ⟨ell₁, h₁, hzero, hnegative, hpositive⟩ := axisNomeNumerator_root
  obtain ⟨u₁, hu₁, he⟩ := axisEll_exists_preimage (show 0 < ell₁ from by linarith [axisEllRootBound_gt])
  have huB : u₁ < axisUB := by
    by_contra hn
    have hel := axisEll_strictAntiOn.antitoneOn axisUB_pos hu₁ (le_of_not_gt hn)
    rw [he, axisEll_axisUB] at hel
    exact (axisEllCutoff_lt_rootBound.trans h₁).not_ge hel
  have hscale (u : ℝ) (hu : 0 < u) : -4*π^2*axisAOne u*nomeTau (axisNome u)^3 < 0 := by
    have ha := (axisA_pos hu).1
    have ht := nomeTau_pos_of_mem (axisNome_mem hu)
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos pi_pos)) ha)
      (pow_pos ht _)
  have hfun (u : ℝ) (hu : 0 < u) (hb : u ≤ axisUB) :
      -4*π^2*axisAOne u*nomeTau (axisNome u)^3*axisXi u =
        axisNomeNumerator (axisEll u) := by
    rw [axisXi_eq_one_to_uB hu hb]
    exact axisNomeNumerator_eq hu
  refine ⟨u₁, ⟨hu₁,huB⟩, ?_, ?_, ?_⟩
  · have h := hfun u₁ hu₁ huB.le
    rw [he, hzero] at h
    exact (mul_eq_zero.mp h).resolve_left (hscale u₁ hu₁).ne
  · intro u hu
    have h := hfun u hu.1 (hu.2.le.trans huB.le)
    have hℓ := axisEll_strictAntiOn hu.1 hu₁ hu.2
    rw [he] at hℓ
    have hp := hpositive _ hℓ
    by_contra hn
    have hle := mul_nonpos_of_nonpos_of_nonneg (hscale u hu.1).le (le_of_not_gt hn)
    linarith
  · intro u hu
    have hup : 0 < u := hu₁.trans hu.1
    have h := hfun u hup hu.2
    have hb : axisEllCutoff ≤ axisEll u := by
      rw [← axisEll_axisUB]
      exact axisEll_strictAntiOn.antitoneOn hup axisUB_pos hu.2
    have hlt := axisEll_strictAntiOn hu₁ hup hu.1
    rw [he] at hlt
    have hp := hnegative _ hb hlt
    by_contra hn
    have hle := mul_nonneg_of_nonpos_of_nonpos (hscale u hup).le (le_of_not_gt hn)
    linarith

end
end PersymmetricExtremals.Chains.SineContinuum
