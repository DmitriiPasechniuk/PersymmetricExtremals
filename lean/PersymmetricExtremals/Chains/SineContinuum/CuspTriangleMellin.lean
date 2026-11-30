import PersymmetricExtremals.Chains.SineContinuum.CuspTriangleData

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter MeasureTheory Set
open scoped Real Topology

noncomputable section

private theorem cuspTriangle_holo (a : ℂ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w => cuspG w * (w+a)^2) z := by
  have h := cuspG_differentiableAt hz
  fun_prop

private theorem cuspTriangle_constant_difference
    {P Q : ℂ → ℂ}
    (hP : ∀ z : ℂ, 0 < z.im → HasDerivAt P (cuspTriangleMinus z) z)
    (hQ : ∀ z : ℂ, 0 < z.im → HasDerivAt Q (cuspTrianglePlus z) z)
    {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im) :
    P (cuspGamma v)-Q v = P (cuspGamma w)-Q w := by
  let F (z : ℂ) := P (cuspGamma z)-Q z
  have hD (z : ℂ) (hz : 0 < z.im) : HasDerivAt F 0 z := by
    have hd := ((hP _ (cuspGamma_im_pos hz)).comp z (cuspGamma_hasDerivAt hz)).sub (hQ z hz)
    rw [cuspTriangle_circular_pullback hz, sub_self] at hd
    exact hd
  have hconst := IsOpen.eqOn_of_deriv_eq cuspHalfPlane_open
    cuspHalfPlane_convex.isPreconnected
    (f := F) (g := fun _ => F w)
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _)
    (fun z hz => by simp [(hD z hz).deriv])
    (show w ∈ {z : ℂ | 0 < z.im} from hw) rfl
  exact hconst hv

private theorem cuspTriangle_horiz_limit
    (f P : ℂ → ℂ)
    (hD : ∀ z : ℂ, 0 < z.im → HasDerivAt P (f z) z)
    (C : ℝ) (_hC : 0 ≤ C)
    (hb : ∀ X Y : ℝ, |X| ≤ 1 → 1 ≤ Y →
      ‖f ((X:ℂ)+cuspImaginary Y)‖ ≤ C*Y^4*Real.exp (-2*π*Y))
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb' : b ≤ 1) :
    Tendsto (fun Y : ℝ => P ((b:ℂ)+cuspImaginary Y)-P ((a:ℂ)+cuspImaginary Y))
       atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y : ℝ => ((b-a)*C)*(Y^4*Real.exp (-2*π*Y))) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (2*π) Real.two_pi_pos
    simpa [Real.rpow_natCast] using h.const_mul ((b-a)*C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  let R (X : ℝ) := P ((X:ℂ)+cuspImaginary Y)
  have hR (X : ℝ) : HasDerivAt R (f ((X:ℂ)+cuspImaginary Y)) X := by
    have hy : 0 < (((X:ℂ)+cuspImaginary Y)).im := by simp; linarith
    have h := (hD _ hy).comp (X:ℂ)
      ((hasDerivAt_id (X:ℂ)).add_const (cuspImaginary Y))
    simpa only [id, one_mul, mul_one, R, Function.comp_apply] using h.comp_ofReal
  have hR' (X : ℝ) (hX : X ∈ Ico a b) :
      ‖f ((X:ℂ)+cuspImaginary Y)‖ ≤ C*Y^4*Real.exp (-2*π*Y) :=
    hb X Y (abs_le.mpr ⟨ha.trans hX.1, hX.2.le.trans hb'⟩) hY
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (hR x).hasDerivWithinAt) hR' b (right_mem_Icc.mpr hab)
  convert h using 1
  ring

private theorem norm_strip_theta (X Y : ℝ) (hX : |X| ≤ 1) (hY : 1 ≤ Y) :
    ‖(X:ℂ)+cuspImaginary Y‖ ≤ 2*Y := by
  rw [cuspImaginary]
  have hn := norm_add_le (X:ℂ) (I*(Y:ℂ))
  rw [norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (by linarith : 0 ≤ Y)] at hn
  linarith

private theorem cuspTriangle_horizontal_edgelimits {P Q : ℂ → ℂ}
    (hP : ∀ z : ℂ, 0 < z.im → HasDerivAt P (cuspTriangleMinus z) z)
    (hQ : ∀ z : ℂ, 0 < z.im → HasDerivAt Q (cuspTrianglePlus z) z) :
    Tendsto (fun Y : ℝ => P (1/4+cuspImaginary Y)-P (cuspImaginary Y)) atTop (𝓝 0) ∧
    Tendsto (fun Y : ℝ => Q (cuspImaginary Y)-Q (cuspImaginary Y-1/4)) atTop (𝓝 0) ∧
    Tendsto (fun Y : ℝ => P (cuspFrickeMap 4 (cuspImaginary Y)) -
      P (cuspFrickeMap 4 (cuspImaginary Y-1))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hG⟩ := cuspG_uniform_decay
  have hW (X Y : ℝ) (hY : 1≤Y) :
      ‖cuspG ((X:ℂ)+cuspImaginary Y)‖ ≤ C*Real.exp (-2*π*Y) := by
    have h := hG ((X:ℂ)+cuspImaginary Y) (by simp; linarith)
    simpa only [add_im, ofReal_im, cuspImaginary_im, zero_add] using h
  have hstrip (a : ℂ) (ha : ‖a‖ ≤ 1) (X Y : ℝ) (hX : |X| ≤ 1) (hY : 1≤Y) :
      ‖((X:ℂ)+cuspImaginary Y)+a‖ ≤ 3*Y := by
    have h := (norm_add_le ((X:ℂ)+cuspImaginary Y) a).trans
      (add_le_add (norm_strip_theta X Y hX hY) ha)
    linarith
  have hB (a : ℂ) (ha : ‖a‖ ≤ 1) (X Y : ℝ) (hX : |X|≤1) (hY : 1≤Y) :
      ‖cuspG ((X:ℂ)+cuspImaginary Y) * (((X:ℂ)+cuspImaginary Y)+a)^2‖ ≤
      (36*C)*Y^4*Real.exp (-2*π*Y) := by
    rw [norm_mul,norm_pow]
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hstrip a ha X Y hX hY) 2
    have hy : 0 ≤ Y := by linarith
    have hy₂ : Y^2 ≤ Y^4 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) hY 2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg Y)]
    calc
      _ ≤ (C*Real.exp (-2*π*Y))*(3*Y)^2 :=
        mul_le_mul (hW X Y hY) h₂ (by positivity) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ C*Real.exp (-2*π*Y) by positivity)
        nlinarith only [h, mul_nonneg (show 0 ≤ C*Real.exp (-2*π*Y) by positivity) (sq_nonneg Y)]
  have hL := cuspTriangle_horiz_limit cuspTriangleMinus P hP (36*C) (by positivity)
    (by simpa only [cuspTriangleMinus,sub_eq_add_neg] using
      (hB (-(1/4:ℂ)) (by rw [norm_neg, norm_div]; norm_num)))
    (a:=0) (b:=1/4) (by norm_num) (by norm_num) (by norm_num)
  have hR := cuspTriangle_horiz_limit cuspTrianglePlus Q hQ (36*C) (by positivity)
    (by simpa only [cuspTrianglePlus] using (hB (1/4:ℂ) (by rw [norm_div]; norm_num)))
    (a:=-1/4) (b:=0) (by norm_num) (by norm_num) (by norm_num)
  let Pₛ (z : ℂ) := P (cuspFrickeMap 4 z)
  let fₛ (z : ℂ) := -cuspG z*z^2*(1+z)^2
  have hs (z : ℂ) (hz : 0 < z.im) : HasDerivAt Pₛ (fₛ z) z := by
    have h := (hP _ (cuspFrickeMap_im_pos (by norm_num) hz)).comp z
      (cuspFricke_hasDerivAt hz)
    rw [cuspTriangle_fricke_pullback hz] at h
    exact h
  have hbs (X Y : ℝ) (hX : |X|≤1) (hY : 1≤Y) :
      ‖fₛ ((X:ℂ)+cuspImaginary Y)‖ ≤ (36*C)*Y^4*Real.exp (-2*π*Y) := by
    let z := (X:ℂ)+cuspImaginary Y
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_strip_theta X Y hX hY) 2
    have h₃ : ‖1+z‖^2 ≤ (3*Y)^2 := by
      rw [add_comm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hstrip 1 (by simp) X Y hX hY) _
    change ‖-cuspG z*z^2*(1+z)^2‖ ≤ _
    rw [norm_mul,norm_mul,norm_neg,norm_pow,norm_pow]
    calc
      _ ≤ (C*Real.exp (-2*π*Y))*(2*Y)^2*(3*Y)^2 :=
        mul_le_mul (mul_le_mul (hW X Y hY) h₂ (by positivity) (by positivity))
          h₃ (by positivity) (by positivity)
      _ = _ := by ring
  have hS := cuspTriangle_horiz_limit fₛ Pₛ hs (36*C) (by positivity) hbs
    (a:=-1) (b:=0) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · simpa using hL
  · simpa only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
      zero_add, neg_div, sub_eq_add_neg, add_comm] using hR
  · simpa [Pₛ,sub_eq_add_neg,add_comm] using hS

private theorem cuspInterval_tendsto {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Y : ℝ => ∫ y in 1/(c*Y)..Y, f y) atTop
      (𝓝 (∫ y in Ioi (0:ℝ), f y)) := by
  let a (Y : ℝ) := 1/(c*Y)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
    change Tendsto (fun Y : ℝ => (c*Y)⁻¹) atTop (𝓝 0) at h
    simpa only [a, one_div] using h
  have hcov : AECover (volume.restrict (Ioi (0:ℝ))) atTop (fun Y : ℝ => Ioc (a Y) Y) :=
    aecover_restrict_of_ae_imp measurableSet_Ioi
      (ae_of_all _ (fun x (hx : 0<x) => by
        filter_upwards [ha.eventually_lt_const hx, eventually_ge_atTop x] with Y h₁ h₂
        exact ⟨h₁,h₂⟩)) (fun _ => measurableSet_Ioc)
  have h := hcov.integral_tendsto_of_countably_generated hf
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (1/c))] with Y hY
  have hY₁ := (le_max_left 1 (1/c)).trans hY
  have hY₂ := (le_max_right 1 (1/c)).trans hY
  have hCY : 1 ≤ c*Y := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hY₂
  have ha₀ : 0 < a Y := by unfold a; positivity
  have ha₁ : a Y ≤ 1 := (div_le_one (by positivity : 0 < c*Y)).2 hCY
  rw [intervalIntegral.integral_of_le (ha₁.trans hY₁)]
  rw [Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc (a Y) Y ⊆ Ioi 0 := fun x hx => ha₀.trans hx.1
  rw [Set.inter_eq_left.mpr hsub]

private theorem cuspTriangle_twisted_vertical {P : ℂ → ℂ}
    (hP : ∀ z : ℂ, 0 < z.im → HasDerivAt P (cuspTriangleMinus z) z)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y:ℂ)^2*cuspTwist (cuspImaginary y)) =
      P (1/4+cuspImaginary b)-P (1/4+cuspImaginary a) := by
  have hi : IntegrableOn (fun y : ℝ => (y:ℂ)^2*cuspTwist (cuspImaginary y)) (Ioi 0) := by
    simpa only [MellinConvergent, show (3:ℂ)-1=2 by norm_num, cpow_ofNat,
      smul_eq_mul, Function.comp_apply] using cuspMTwist_convergent 3
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have hy₀ : 0<y := ha.trans_le ((uIcc_of_le hab ▸ hy).1)
    have hyi : 0 < (1/4+cuspImaginary y).im := by simp [hy₀]
    have hc : HasDerivAt (fun w : ℂ => 1/4+I*w) I (y:ℂ) :=
      ((hasDerivAt_id (y:ℂ)).const_mul I |>.const_add (1/4)).congr_deriv (by ring)
    have H := (hP _ hyi).comp (y:ℂ) hc
    refine H.comp_ofReal.congr_deriv ?_
    rw [cuspTwist_eq_shift (by simpa using hy₀),cuspTriangleMinus]
    change cuspG (1/4+cuspImaginary y) *
      (1/4+cuspImaginary y-1/4)^2 * I = _
    rw [show (1/4+cuspImaginary y-1/4) = cuspImaginary y by ring,
      cuspImaginary, mul_pow, I_sq]
    ring
  · have hsub : uIcc a b ⊆ Ioi 0 := by
      rw [uIcc_of_le hab]
      exact fun _ hy => ha.trans_le hy.1
    exact (hi.mono_set hsub).intervalIntegrable

private theorem cuspTriangle_untwisted_vertical {P Q : ℂ → ℂ}
    (hP : ∀ z : ℂ, 0 < z.im → HasDerivAt P (cuspTriangleMinus z) z)
    (hQ : ∀ z : ℂ, 0 < z.im → HasDerivAt Q (cuspTrianglePlus z) z)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y:ℂ)*cuspG (cuspImaginary y)) =
      (P (cuspImaginary b)-Q (cuspImaginary b)) -
      (P (cuspImaginary a)-Q (cuspImaginary a)) := by
  have hi : IntegrableOn (fun y : ℝ => (y:ℂ)*cuspG (cuspImaginary y)) (Ioi 0) := by
    simpa only [MellinConvergent, show (2:ℂ)-1=1 by norm_num, cpow_one,
      smul_eq_mul, Function.comp_apply] using cuspM_convergent 2
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have hy₀ : 0<y := ha.trans_le ((uIcc_of_le hab ▸ hy).1)
    have hyi : 0 < (cuspImaginary y).im := by simpa
    have hc : HasDerivAt (fun w : ℂ => I*w) I (y:ℂ) :=
      (hasDerivAt_id (y:ℂ)).const_mul I |>.congr_deriv (by ring)
    have H := ((hP _ hyi).sub (hQ _ hyi)).comp (y:ℂ) hc
    refine H.comp_ofReal.congr_deriv ?_
    change (cuspTriangleMinus (cuspImaginary y)-cuspTrianglePlus (cuspImaginary y))*I = _
    rw [show cuspTriangleMinus (cuspImaginary y)-cuspTrianglePlus (cuspImaginary y) =
      -cuspImaginary y*cuspG (cuspImaginary y) by
        dsimp only [cuspTriangleMinus,cuspTrianglePlus]; ring]
    rw [show -cuspImaginary y*cuspG (cuspImaginary y)*I =
      -(I^2)*(y:ℂ)*cuspG (cuspImaginary y) by simp only [cuspImaginary]; ring,
      I_sq, neg_neg, one_mul]
  · have hsub : uIcc a b ⊆ Ioi 0 := by
      rw [uIcc_of_le hab]
      exact fun _ hy => ha.trans_le hy.1
    exact (hi.mono_set hsub).intervalIntegrable

/-- The two ideal-triangle periods agree. The primitive identity evaluates the
two short cusp sides using the horizontal segments of the proof. -/
theorem cuspM_twist_three_eq_two : cuspMTwist 3 = cuspM 2 := by
  obtain ⟨P,hP⟩ := cuspHalfPlane_isExact
    (f := cuspTriangleMinus) (fun z hz => by
      unfold cuspTriangleMinus
      have h := cuspG_differentiableAt hz
      fun_prop)
  obtain ⟨Q,hQ⟩ := cuspHalfPlane_isExact
    (f := cuspTrianglePlus) (fun z hz => cuspTriangle_holo (1/4) hz)
  let F (Y : ℝ) := ∫ y in 1/(16*Y)..Y, (y:ℂ)^2*cuspTwist (cuspImaginary y)
  let G (Y : ℝ) := ∫ y in 1/(4*Y)..Y, (y:ℂ)*cuspG (cuspImaginary y)
  have hF : Tendsto F atTop (𝓝 (cuspMTwist 3)) := by
    rw [cuspMTwist,mellin]
    simp only [show (3:ℂ)-1=2 by norm_num, cpow_ofNat, smul_eq_mul, Function.comp_apply]
    apply cuspInterval_tendsto _ (by norm_num)
    simpa only [MellinConvergent, show (3:ℂ)-1=2 by norm_num, cpow_ofNat,
      smul_eq_mul, Function.comp_apply] using cuspMTwist_convergent 3
  have hG : Tendsto G atTop (𝓝 (cuspM 2)) := by
    rw [cuspM,mellin]
    simp only [show (2:ℂ)-1=1 by norm_num, cpow_one, smul_eq_mul, Function.comp_apply]
    apply cuspInterval_tendsto _ (by norm_num)
    simpa only [MellinConvergent, show (2:ℂ)-1=1 by norm_num, cpow_one,
      smul_eq_mul, Function.comp_apply] using cuspM_convergent 2
  obtain ⟨hL,hR,hS⟩ := cuspTriangle_horizontal_edgelimits hP hQ
  have hsum := (hL.add hR).add hS
  simp only [zero_add] at hsum
  have hEq : Tendsto (fun Y => F Y-G Y) atTop (𝓝 0) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
    have hy : 0<Y := by linarith
    have hlow (c : ℝ) (hc : 1 ≤ c) : 1/(c*Y) ≤ Y := by
      apply (div_le_iff₀ (by positivity)).2
      have h : 1≤Y^2 := by nlinarith
      have hcY := mul_le_mul_of_nonneg_right hc (sq_nonneg Y)
      nlinarith
    have hF' := cuspTriangle_twisted_vertical hP
      (a:=1/(16*Y)) (b:=Y) (by positivity) (hlow _ (by norm_num))
    have hG' := cuspTriangle_untwisted_vertical hP hQ
      (a:=1/(4*Y)) (b:=Y) (by positivity) (hlow _ (by norm_num))
    have hz₁ : 0 < (cuspImaginary Y-1/4).im := by simp [hy]
    have hz₂ : 0 < (cuspImaginary (1/(4*Y))).im := by simp; positivity
    have hγ := cuspTriangle_constant_difference hP hQ hz₁ hz₂
    rw [cuspGamma_right_horocycle Y hy,cuspGamma_left_horocycle Y hy] at hγ
    have hFr := cuspFrickeMap_imaginary (a:=4) (y:=Y) (by norm_num) hy
    dsimp only [F,G]
    rw [hF',hG',hFr]
    linear_combination hγ
  exact sub_eq_zero.mp (tendsto_nhds_unique (hF.sub hG) hEq)

theorem cuspLTwist_three_eq_pi_mul_two : cuspLTwist 3 = (π:ℂ)*cuspL 2 := by
  have hΓ2 : Gamma 2 = 1 := by simp
  have hΓ3 : Gamma 3 = 2 := by simp [Nat.factorial]
  rw [cuspLTwist,cuspL,cuspM_twist_three_eq_two,hΓ2,hΓ3,cpow_ofNat,cpow_ofNat]
  ring


end
end PersymmetricExtremals.Chains.SineContinuum
