import Mathlib.MeasureTheory.Function.JacobianOneDim
import PersymmetricExtremals.Chains.SineContinuum.CuspDirichlet
import PersymmetricExtremals.Chains.SineContinuum.CuspFastEstimates

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter MeasureTheory
open scoped Real Topology

noncomputable section

private theorem fourInv_image :
    (fun y : ℝ => 1 / (4*y)) '' Ioi (1/2) = Ioo 0 (1/2) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (1/2 : ℝ) < y := hy
    have h : 0 < 4*y := by linarith
    exact ⟨by positivity, (div_lt_iff₀ h).2 (by linarith)⟩
  · intro hx
    have hx₀ : 0 < x := hx.1
    have h : 0 < 4*x := by positivity
    refine ⟨1/(4*x), (lt_div_iff₀ h).2 (by linarith [hx.2]), ?_⟩
    field_simp

/-- Fold the part of the Mellin integral below one half by the Fricke involution. -/
theorem cuspM_two_fold :
    cuspM 2 = ∫ y in Ioi (1/2 : ℝ), cuspG (cuspImaginary y) * ((y : ℂ) + 4*(y : ℂ)^3) := by
  let F (y : ℝ) := (y : ℂ) * cuspG (cuspImaginary y)
  let a : ℝ := 1/2
  have hF : IntegrableOn F (Ioi 0) := by
    simpa only [MellinConvergent, show (2 : ℂ) - 1 = 1 by norm_num,
      cpow_one, Function.comp_apply, smul_eq_mul, F] using cuspM_convergent 2
  have hsplit :
      (∫ y in Ioi 0, F y) = (∫ y in Ioo 0 a, F y) + ∫ y in Ioi a, F y := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_union]
    · rw [Ioc_union_Ioi_eq_Ioi (by norm_num [a])]
    · exact Ioc_disjoint_Ioi le_rfl
    · exact measurableSet_Ioi
    · exact hF.mono_set (fun _ hy => hy.1)
    · exact hF.mono_set (Ioi_subset_Ioi (by norm_num [a]))
  have hstep :
      (∫ y in Ioo 0 a, F y) = ∫ y in Ioi a, (4 * (y : ℂ)^3) * cuspG (cuspImaginary y) := by
    have hD (y : ℝ) (hy : y ∈ Ioi a) :
        HasDerivWithinAt (fun t : ℝ => 1 / (4*t)) (-4/(4*y)^2) (Ioi a) y := by
      have h : 0 < y := (show (0 : ℝ) < a by norm_num [a]).trans hy
      have hL : HasDerivAt (fun t : ℝ => 4*t) 4 y :=
        (hasDerivAt_id y).const_mul 4 |>.congr_deriv (by ring)
      have H := (hasDerivAt_inv (by positivity : (4 : ℝ)*y ≠ 0)).comp y hL
      have hFun : (fun t : ℝ => 1 / (4*t)) = Inv.inv ∘ (fun t : ℝ => 4*t) :=
        funext fun t => one_div _
      rw [hFun]
      refine (H.congr_deriv ?_).hasDerivWithinAt
      ring
    have hanti : AntitoneOn (fun t : ℝ => 1 / (4*t)) (Ioi a) := by
      intro x hx y hy h
      have hx₀ : 0 < x := (show (0 : ℝ) < a by norm_num [a]).trans hx
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h := integral_image_eq_integral_deriv_smul_of_antitoneOn
      measurableSet_Ioi hD hanti F
    rw [show (fun y : ℝ => 1 / (4 * y)) '' Ioi a = Ioo 0 a from fourInv_image] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy₀ : 0 < y := (show (0 : ℝ) < a by norm_num [a]).trans hy
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy₀.ne'
    dsimp only [F]
    rw [cuspG_imaginary_fricke hy₀, Complex.real_smul]
    push_cast
    field_simp
    ring
  have hF' : IntegrableOn (fun y : ℝ => (y : ℂ)^3 * cuspG (cuspImaginary y)) (Ioi 0) := by
    simpa only [MellinConvergent, show (4 : ℂ) - 1 = 3 by norm_num,
      cpow_ofNat, Function.comp_apply, smul_eq_mul] using cuspM_convergent 4
  have hG : IntegrableOn (fun y : ℝ => (4 * (y : ℂ)^3) * cuspG (cuspImaginary y)) (Ioi a) := by
    have h4 := (hF'.mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ a by norm_num [a]))).const_mul (4:ℂ)
    refine h4.congr ?_
    filter_upwards [] with y
    ring
  rw [cuspM, mellin, show (2 : ℂ) - 1 = 1 by norm_num]
  simp only [cpow_one, Function.comp_apply, smul_eq_mul]
  change (∫ y in Ioi 0, F y) = _
  rw [hsplit, hstep, ← integral_add hG (hF.mono_set (Ioi_subset_Ioi (by norm_num [a])))]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  unfold F
  ring

private theorem integral_exp_mul_mellin_weight {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => Real.exp (-c*y)*(y+4*y^3)) (Ioi (1/2)) ∧
    (∫ y in Ioi (1/2 : ℝ), Real.exp (-c*y)*(y+4*y^3)) =
      Real.exp (-c/2)*(1/c+4/c^2+12/c^3+24/c^4) := by
  let a : ℝ := 1/2
  let Q (y : ℝ) := -((1/c+24/c^3)*y + (4/c)*y^3 + (12/c^2)*y^2 + (1/c^2+24/c^4))
  let E (y : ℝ) := Real.exp (-c*y)
  let f (y : ℝ) := Q y * E y
  have hder (y : ℝ) : HasDerivAt f (E y*(y+4*y^3)) y := by
    have h := hasDerivAt_id y
    have hQ := (((h.const_mul (1/c+24/c^3)).add ((h.pow 3).const_mul (4/c))).add
      ((h.pow 2).const_mul (12/c^2))).add_const (1/c^2+24/c^4)
    have hE := (h.const_mul (-c)).exp
    have hQE := hQ.neg.mul hE
    apply hQE.congr_deriv
    simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, id, mul_one, E]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hzero (n : ℕ) :
      Tendsto (fun y : ℝ => y^n * E y) atTop (𝓝 0) := by
    simpa only [E, Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := ((((hzero 1).const_mul (1/c+24/c^3)).add ((hzero 3).const_mul (4/c))).add
      ((hzero 2).const_mul (12/c^2))).add ((hzero 0).const_mul (1/c^2+24/c^4))
    simp only [mul_zero, zero_add] at h
    have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr fun y => ?_
    dsimp [f,Q]
    ring
  have hnonneg : ∀ y ∈ Ioi a, 0 ≤ E y*(y+4*y^3) := fun y hy => by
    have hy₀ : 0 < y := (by norm_num [a] : 0 < a).trans hy
    positivity
  have hg := integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hder y) hnonneg hlim
  refine ⟨hg, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hder y) hg hlim]
  simp only [zero_sub, f, Q, E, a]
  rw [show -c * (1/2) = -c/2 by ring]
  ring

theorem cuspFastBracket_nonneg (n : ℕ) : 0 ≤ cuspFastBracket n := by
  unfold cuspFastBracket
  positivity

private theorem cuspFastBracket_uniform (n : ℕ) (hn : 0 < n) : cuspFastBracket n ≤ 2 := by
  let x : ℝ := π * n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 3 ≤ x := by dsimp [x]; nlinarith [Real.pi_gt_d2]
  have hx0 : 0 < x := by linarith
  have ht : cuspFastBracket n = 1/(2*x)+1/x^2+3/(2*x^3)+3/(2*x^4) := by
    unfold cuspFastBracket x
    ring
  rw [ht]
  calc
    _ ≤ 1/(2*3)+1/(3:ℝ)^2+3/(2*(3:ℝ)^3)+3/(2*(3:ℝ)^4) := by gcongr
    _ ≤ 2 := by norm_num

private theorem cuspFastBracket_exp_integral (n : ℕ) (hn : 0 < n) :
    let E (y : ℝ) := Real.exp (-(2*π*n)*y)*(y+4*y^3)
    IntegrableOn E (Ioi (1/2)) ∧
    (∫ y in Ioi (1/2 : ℝ), E y) = Real.exp (-π*n)*cuspFastBracket n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hi,ht⟩ := integral_exp_mul_mellin_weight (show 0 < 2*π*(n:ℝ) by positivity)
  refine ⟨hi, ?_⟩
  rw [ht, show -(2*π*(n:ℝ))/2 = -π*n by ring]
  unfold cuspFastBracket
  field_simp
  ring


/-- The fast series computed from the odd Fourier coefficients. -/
theorem cuspM_two_fast_hasSum :
    HasSum (fun k : ℕ => cuspCoefficient (2*k+1) *
      ((Real.exp (-π*(2*k+1 : ℕ))*cuspFastBracket (2*k+1) : ℝ) : ℂ)) (cuspM 2) := by
  let n (k : ℕ) := 2*k+1
  let E (m : ℕ) (y : ℝ) := Real.exp (-(2*π*(m : ℝ))*y)*(y+4*y^3)
  let F (k : ℕ) (y : ℝ) := cuspCoefficient (n k) * (E (n k) y : ℂ)
  let a : ℝ := 1/2
  have hn (k : ℕ) : 0 < n k := by dsimp [n]; omega
  have hi (k : ℕ) : IntegrableOn (F k) (Ioi a) :=
    (cuspFastBracket_exp_integral (n k) (hn k)).1.ofReal.const_mul _
  have heq (k : ℕ) :
      (∫ y in Ioi a, F k y) =
        cuspCoefficient (n k) * ((Real.exp (-π*(n k : ℝ))*cuspFastBracket (n k) : ℝ) : ℂ) := by
    rw [show F k = fun y => cuspCoefficient (n k) * (E (n k) y : ℂ) from rfl,
      integral_const_mul, integral_complex_ofReal, (cuspFastBracket_exp_integral _ (hn k)).2]
  have hnorm (k : ℕ) :
      (∫ y in Ioi a, ‖F k y‖) =
        ‖cuspCoefficient (n k)‖ * (Real.exp (-π*(n k : ℝ))*cuspFastBracket (n k)) := by
    rw [← (cuspFastBracket_exp_integral _ (hn k)).2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy₀ : 0 < y := (by norm_num [a] : 0 < a).trans hy
    dsimp only [F]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold E; positivity)]
  obtain ⟨C, hC, hbound⟩ := cuspCoefficient_cube_bound
  have hsum : Summable fun k : ℕ => ∫ y in Ioi a, ‖F k y‖ := by
    have hinj : Function.Injective n := by intro k l h; dsimp [n] at h; omega
    have h := ((Real.summable_pow_mul_exp_neg_nat_mul 3 Real.pi_pos).comp_injective hinj).mul_left (C*2)
    refine h.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    rw [hnorm, ← mul_assoc]
    calc
      _ ≤ (C*(n k : ℝ)^3 * Real.exp (-π*(n k : ℝ))) * 2 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (hbound _ (hn k)) (by positivity))
          (cuspFastBracket_uniform _ (hn k)) (cuspFastBracket_nonneg _)
          (by positivity)
      _ = _ := by dsimp only [Function.comp_apply]; ring
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  have hF (y : ℝ) (hy : y ∈ Ioi a) :
      (∑' k, F k y) = cuspG (cuspImaginary y) * ((y : ℂ) + 4*(y : ℂ)^3) := by
    have hy₀ : 0 < y := (by norm_num [a] : 0 < a).trans hy
    have hFourier := (cuspG_hasSum (z := cuspImaginary y) (by simpa using hy₀)).mul_right
      ((y : ℂ) + 4*(y : ℂ)^3)
    refine (hFourier.congr_fun fun k => ?_).tsum_eq
    have hq (m : ℕ) :
        cuspNome (cuspImaginary y) ^ m = (Real.exp (-(2*π*(m : ℝ))*y) : ℂ) := by
      rw [cuspNome, cuspImaginary, ← Complex.exp_nat_mul, Complex.ofReal_exp]
      congr 1
      push_cast
      calc
        _ = 2*(π : ℂ)*m*y*I^2 := by ring
        _ = _ := by rw [I_sq]; ring
    dsimp [F,E,n]
    rw [hq]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hF, ← cuspM_two_fold] at h
  exact h.congr_fun fun k => (heq k).symm


end
end PersymmetricExtremals.Chains.SineContinuum
