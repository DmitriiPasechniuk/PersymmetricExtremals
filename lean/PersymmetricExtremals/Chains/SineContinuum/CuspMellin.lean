import PersymmetricExtremals.Chains.SineContinuum.CuspFormFricke
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Set Filter Asymptotics MeasureTheory
open scoped Real Topology

noncomputable section

theorem cuspNome_norm (z : ℂ) : ‖cuspNome z‖ = Real.exp (-2 * π * z.im) := by
  rw [cuspNome, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem cuspG_uniform_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 / 8 ≤ z.im →
      ‖cuspG z‖ ≤ C * Real.exp (-2 * π * z.im) := by
  let r := Real.exp (-π / 2)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hr0 : 0 < r := Real.exp_pos _
  have hP : DifferentiableOn ℂ cuspEtaProduct (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.fun_pow 12
  have hc : ContinuousOn (fun q => ‖cuspEtaProduct q‖) (Metric.closedBall (0 : ℂ) r) :=
    hP.continuousOn.norm.mono (Metric.closedBall_subset_ball hr)
  obtain ⟨u, hu, humax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr0.le⟩ hc
  refine ⟨‖cuspEtaProduct u‖, norm_nonneg _, fun z hz => ?_⟩
  have hq : cuspNome z ^ 2 ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow, cuspNome_norm, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [r]
    have h := Real.pi_pos
    nlinarith
  rw [cuspG_eq_nome, norm_mul, cuspNome_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right ((isMaxOn_iff.mp humax) _ hq) (Real.exp_pos _).le

theorem cuspG_differentiableAt {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ cuspG z := by
  have hz2 : 0 < (2 * z).im := by simpa [Complex.mul_im] using mul_pos (by norm_num : (0:ℝ)<2) hz
  exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz2).comp z
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 2 * w) z)).pow 12

theorem cuspG_axis_continuous : ContinuousOn (cuspG ∘ cuspImaginary) (Ioi 0) := by
  intro y hy
  exact ((cuspG_differentiableAt (by simpa using hy : 0 < (cuspImaginary y).im)).continuousAt.comp
    (by unfold cuspImaginary; fun_prop)).continuousWithinAt

theorem cuspTwist_axis_continuous : ContinuousOn (cuspTwist ∘ cuspImaginary) (Ioi 0) := by
  have h : ContinuousOn (fun y => -I * cuspG (cuspImaginary y + 1 / 4)) (Ioi 0) := by
    intro y hy
    have hy' : 0 < (cuspImaginary y + (1 / 4 : ℂ)).im := by
      simpa [Complex.add_im, Complex.div_im, Complex.normSq] using hy
    have hinner : ContinuousAt (fun x : ℝ => cuspImaginary x + (1 / 4 : ℂ)) y := by
      unfold cuspImaginary
      fun_prop
    have hcomp : ContinuousAt (fun x : ℝ => cuspG (cuspImaginary x + 1 / 4)) y :=
      (cuspG_differentiableAt hy').continuousAt.comp
        (f := fun x : ℝ => cuspImaginary x + (1 / 4 : ℂ)) hinner
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  apply h.congr
  intro y hy
  exact cuspTwist_eq_shift (by simpa using hy)

theorem cuspAxis_uniform_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 / 8 ≤ y →
      ‖cuspG (cuspImaginary y)‖ ≤ C * Real.exp (-2 * π * y) ∧
      ‖cuspTwist (cuspImaginary y)‖ ≤ C * Real.exp (-2 * π * y) := by
  obtain ⟨C, hC0, hC⟩ := cuspG_uniform_decay
  refine ⟨C, hC0, fun y hy => ⟨?_, ?_⟩⟩
  · simpa using hC (cuspImaginary y) (by simpa using hy)
  · have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
    have hi : (cuspImaginary y + (1 / 4 : ℂ)).im = y := by
      simp [Complex.add_im, Complex.normSq]
    rw [cuspTwist_eq_shift (by simpa using hy0), norm_mul, norm_neg, norm_I, one_mul]
    simpa [hi] using hC (cuspImaginary y + 1 / 4) (by rw [hi]; exact hy)

private theorem cuspDecay_at_zero {f : ℝ → ℂ} {a C : ℝ} (ha : 0 < a)
    (hbound : ∀ y : ℝ, 1 / 8 ≤ y → ‖f y‖ ≤ C * Real.exp (-2 * π * y))
    (hfricke : ∀ y : ℝ, 0 < y → f (1 / (a ^ 2 * y)) = (a * (y : ℂ)) ^ 6 * f y) :
    f =O[𝓝[>] 0] (fun y : ℝ => y⁻¹ ^ 6 * Real.exp (-2 * π / (a ^ 2 * y))) := by
  apply IsBigO.of_bound (C / a ^ 6)
  have hh : ∀ᶠ y in 𝓝[>] (0 : ℝ), y < 8 / a ^ 2 :=
    (eventually_lt_nhds (by positivity : (0:ℝ) < 8 / a ^ 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hh, self_mem_nhdsWithin] with y hsmall (hy : 0 < y)
  have hden : 0 < a ^ 2 * y := by positivity
  have hheight : 1 / 8 ≤ 1 / (a ^ 2 * y) := by
    apply (div_le_div_iff₀ (by norm_num) hden).2
    rw [lt_div_iff₀ (by positivity : 0 < a^2)] at hsmall
    linarith
  have hnorm : ‖f (1 / (a ^ 2 * y))‖ = (a * y) ^ 6 * ‖f y‖ := by
    rw [hfricke y hy, norm_mul, norm_pow, ← ofReal_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ a*y)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ‖f y‖ = ‖f (1 / (a ^ 2 * y))‖ / (a * y) ^ 6 := by
      rw [hnorm]
      field_simp
    _ ≤ (C * Real.exp (-2 * π * (1 / (a ^ 2 * y)))) / (a * y) ^ 6 :=
      div_le_div_of_nonneg_right (hbound _ hheight) (by positivity)
    _ = C / a ^ 6 * (y⁻¹ ^ 6 * Real.exp (-2 * π / (a ^ 2 * y))) := by
      rw [show -2 * π * (1 / (a ^ 2 * y)) = -2 * π / (a ^ 2 * y) by ring]
      field_simp

private theorem cuspG_inv_sq {y : ℝ} (hy : 0 < y) :
    (cuspG ∘ cuspImaginary) (1 / ((2 : ℝ)^2 * y)) =
      ((2 : ℂ) * (y : ℂ))^6 * (cuspG ∘ cuspImaginary) y := by
  rw [show (2 : ℝ)^2 = 4 by norm_num]
  exact cuspG_imaginary_fricke hy

private theorem cuspTwist_inv_sq {y : ℝ} (hy : 0 < y) :
    (cuspTwist ∘ cuspImaginary) (1 / ((4 : ℝ)^2 * y)) =
      ((4 : ℂ) * (y : ℂ))^6 * (cuspTwist ∘ cuspImaginary) y := by
  rw [show (4 : ℝ)^2 = 16 by norm_num]
  exact cuspTwist_imaginary_fricke hy

theorem cuspG_axis_decay_zero :
    (cuspG ∘ cuspImaginary) =O[𝓝[>] 0]
      (fun y : ℝ => y⁻¹ ^ 6 * Real.exp (-π / (2 * y))) := by
  obtain ⟨C, _, h⟩ := cuspAxis_uniform_decay
  have hbound : ∀ y : ℝ, 1 / 8 ≤ y → ‖cuspG (cuspImaginary y)‖ ≤ C * Real.exp (-2 * π * y) :=
    fun y hy => (h y hy).1
  apply (cuspDecay_at_zero (by norm_num : (0 : ℝ) < 2) hbound
    (fun _ hy => cuspG_inv_sq hy)).congr_right
  intro y
  rw [show -2 * π / ((2 : ℝ)^2 * y) = -π / (2 * y) by ring]

theorem cuspTwist_axis_decay_zero :
    (cuspTwist ∘ cuspImaginary) =O[𝓝[>] 0]
      (fun y : ℝ => y⁻¹ ^ 6 * Real.exp (-π / (8 * y))) := by
  obtain ⟨C, _, h⟩ := cuspAxis_uniform_decay
  have hbound : ∀ y : ℝ, 1 / 8 ≤ y → ‖cuspTwist (cuspImaginary y)‖ ≤ C * Real.exp (-2 * π * y) :=
    fun y hy => (h y hy).2
  apply (cuspDecay_at_zero (by norm_num : (0 : ℝ) < 4) hbound
    (fun _ hy => cuspTwist_inv_sq hy)).congr_right
  intro y
  rw [show -2 * π / ((4 : ℝ)^2 * y) = -π / (8 * y) by ring]

private theorem cuspMellin_scaled (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a)
    (hcont : ContinuousOn f (Ioi 0))
    (htop : f =O[atTop] fun y => Real.exp (-2 * π * y))
    (hfricke : ∀ y : ℝ, 0 < y → f (1 / (a ^ 2 * y)) = ((a : ℂ) * (y : ℂ)) ^ 6 * f y) :
    (∀ s : ℂ, MellinConvergent f s) ∧
      Differentiable ℂ (mellin f) ∧
      (∀ s : ℂ, mellin f s = (a : ℂ) ^ (6 - 2 * s) * mellin f (6 - s)) := by
  let F (x : ℝ) := f (x / a)
  have hcontF : ContinuousOn F (Ioi 0) :=
    hcont.comp (continuous_id.div_const a).continuousOn (fun x hx => div_pos hx ha)
  have hloc : LocallyIntegrableOn F (Ioi 0) volume := hcontF.locallyIntegrableOn measurableSet_Ioi
  have htdiv : Tendsto (fun x : ℝ => x / a) atTop atTop :=
    (tendsto_div_const_atTop_of_pos ha).2 tendsto_id
  have htF : F =O[atTop] fun x => Real.exp (-(2 * π / a) * x) := by
    apply (htop.comp_tendsto htdiv).congr_right
    intro x
    simp only [Function.comp_apply]
    congr 1
    ring
  have htPow (r : ℝ) : F =O[atTop] fun x => x ^ r :=
    htF.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity : 0 < 2 * π / a) r).isBigO
  have hfe (x : ℝ) (hx : 0 < x) : F (1 / x) = (x : ℂ)^6 * F x := by
    dsimp only [F]
    have h := hfricke (x / a) (div_pos hx ha)
    have hl : 1 / (a ^ 2 * (x / a)) = (1 / x) / a := by field_simp
    have hr : ((a : ℂ) * ((x / a : ℝ) : ℂ)) = (x : ℂ) := by
      rw [ofReal_div]
      field_simp [ofReal_ne_zero.mpr ha.ne']
    rw [hl, hr] at h
    exact h
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := 6
      ε := 1
      f₀ := 0
      g₀ := 0
      hf_int := hloc
      hg_int := hloc
      hk := by norm_num
      hε := one_ne_zero
      h_feq := fun x hx => by
        rw [hfe x hx, one_mul, smul_eq_mul,
          show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast, ofReal_pow]
      hf_top := fun r => by simpa only [sub_zero] using htPow r
      hg_top := fun r => by simpa only [sub_zero] using htPow r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hF : F = fun x => f (a⁻¹ * x) := by
    funext x
    simp [F, div_eq_mul_inv, mul_comm]
  have hm (s : ℂ) : mellin F s = (a : ℂ) ^ s * mellin f s := by
    rw [hF, mellin_comp_mul_left f s (inv_pos.mpr ha), smul_eq_mul, ofReal_inv,
      inv_cpow_ofReal_nonneg ha.le, cpow_neg, inv_inv]
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hm' (s : ℂ) : mellin f s = (a : ℂ) ^ (-s) * mellin F s := by
    rw [hm, ← mul_assoc, ← cpow_add _ _ ha0, neg_add_cancel, cpow_zero, one_mul]
  refine ⟨fun s => ?_, ?_, fun s => ?_⟩
  · have h := (hP.hasMellin s).1
    change MellinConvergent F s at h
    rw [hF] at h
    exact (MellinConvergent.comp_mul_left (inv_pos.mpr ha)).mp h
  · rw [show mellin f = fun s => (a : ℂ) ^ (-s) * mellin F s from funext hm']
    have hdiff := hP.differentiable_Λ
    rw [hP.Λ_eq] at hdiff
    exact ((differentiable_id.neg).const_cpow (.inl ha0)).mul hdiff
  · have h := P.functional_equation s
    rw [hP.Λ_eq, hP.symm_Λ_eq] at h
    change mellin F (6 - s) = (1 : ℂ) • mellin F s at h
    rw [one_smul] at h
    rw [hm' s, ← h, hm (6-s), ← mul_assoc, ← cpow_add _ _ ha0,
      show -s + (6 - s) = 6 - 2 * s by ring]

/-- The completed Mellin transform `M(s)` in §8. -/
def cuspM (s : ℂ) : ℂ := mellin (cuspG ∘ cuspImaginary) s

/-- The completed Mellin transform `Mχ(s)` in §8. -/
def cuspMTwist (s : ℂ) : ℂ := mellin (cuspTwist ∘ cuspImaginary) s

/-- The `L`-value normalized by the Gamma factor in §8. -/
def cuspL (s : ℂ) : ℂ := (2 * (π : ℂ)) ^ s * cuspM s / Gamma s

/-- The twisted `L`-value normalized by the same Gamma factor. -/
def cuspLTwist (s : ℂ) : ℂ := (2 * (π : ℂ)) ^ s * cuspMTwist s / Gamma s

private theorem cuspG_mellin_data :
    (∀ s : ℂ, MellinConvergent (cuspG ∘ cuspImaginary) s) ∧
      Differentiable ℂ cuspM ∧ (∀ s : ℂ, cuspM s = (2 : ℂ) ^ (6 - 2 * s) * cuspM (6 - s)) := by
  obtain ⟨C, _, h⟩ := cuspAxis_uniform_decay
  have htop : (cuspG ∘ cuspImaginary) =O[atTop] fun y => Real.exp (-2 * π * y) := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1 / 8 : ℝ)] with y hy
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using (h y hy).1
  exact cuspMellin_scaled (cuspG ∘ cuspImaginary) (by norm_num : (0 : ℝ) < 2)
    cuspG_axis_continuous htop (fun _ hy => cuspG_inv_sq hy)

private theorem cuspTwist_mellin_data :
    (∀ s : ℂ, MellinConvergent (cuspTwist ∘ cuspImaginary) s) ∧
      Differentiable ℂ cuspMTwist ∧
        (∀ s : ℂ, cuspMTwist s = (4 : ℂ) ^ (6 - 2 * s) * cuspMTwist (6 - s)) := by
  obtain ⟨C, _, h⟩ := cuspAxis_uniform_decay
  have htop : (cuspTwist ∘ cuspImaginary) =O[atTop] fun y => Real.exp (-2 * π * y) := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1 / 8 : ℝ)] with y hy
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using (h y hy).2
  exact cuspMellin_scaled (cuspTwist ∘ cuspImaginary) (by norm_num : (0 : ℝ) < 4)
    cuspTwist_axis_continuous htop (fun _ hy => cuspTwist_inv_sq hy)

theorem cuspM_convergent (s : ℂ) : MellinConvergent (cuspG ∘ cuspImaginary) s := cuspG_mellin_data.1 s

theorem cuspMTwist_convergent (s : ℂ) : MellinConvergent (cuspTwist ∘ cuspImaginary) s :=
  cuspTwist_mellin_data.1 s

theorem cuspM_entire : Differentiable ℂ cuspM := cuspG_mellin_data.2.1

theorem cuspMTwist_entire : Differentiable ℂ cuspMTwist := cuspTwist_mellin_data.2.1

theorem cuspM_functional_equation (s : ℂ) :
    cuspM s = (2 : ℂ) ^ (6 - 2 * s) * cuspM (6 - s) := cuspG_mellin_data.2.2 s

theorem cuspMTwist_functional_equation (s : ℂ) :
    cuspMTwist s = (4 : ℂ) ^ (6 - 2 * s) * cuspMTwist (6 - s) := cuspTwist_mellin_data.2.2 s

theorem cuspL_entire : Differentiable ℂ cuspL := by
  change Differentiable ℂ (fun s : ℂ => (2 * (π : ℂ)) ^ s * cuspM s / Gamma s)
  simp_rw [div_eq_mul_inv]
  exact ((differentiable_id.const_cpow (.inl (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))).mul cuspM_entire).mul
    Complex.differentiable_one_div_Gamma

theorem cuspLTwist_entire : Differentiable ℂ cuspLTwist := by
  change Differentiable ℂ (fun s : ℂ => (2 * (π : ℂ)) ^ s * cuspMTwist s / Gamma s)
  simp_rw [div_eq_mul_inv]
  exact ((differentiable_id.const_cpow (.inl (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))).mul cuspMTwist_entire).mul
    Complex.differentiable_one_div_Gamma

theorem cuspL_two_eq_four : cuspL 2 = (6 / (π : ℂ)^2) * cuspL 4 := by
  have hm := cuspM_functional_equation 2
  rw [show (6 : ℂ) - 2 * 2 = (2 : ℕ) by norm_num, cpow_natCast, show (6 : ℂ) - 2 = 4 by norm_num]
    at hm
  have hΓ2 : Gamma 2 = 1 := by simp
  have hΓ4 : Gamma 4 = 6 := by
    simp [Nat.factorial]
  unfold cuspL
  rw [hm, hΓ2, hΓ4, show (2 : ℂ) = (2 : ℕ) by norm_num, cpow_natCast,
    show (4 : ℂ) = (4 : ℕ) by norm_num, cpow_natCast]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

end
end PersymmetricExtremals.Chains.SineContinuum
