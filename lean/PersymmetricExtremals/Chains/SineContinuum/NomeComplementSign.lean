import PersymmetricExtremals.Chains.SineContinuum.NomeComplementBounds
import PersymmetricExtremals.Chains.SineContinuum.AxisKernelComplement

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set
open scoped Topology

/-- The exponential bound for the fourth term of the complementary-nome bracket. -/
theorem complementary_cubic_exp_bound {s : ℝ} (hs : 1 ≤ s) :
    s^3 * exp (-4*π*s) ≤ exp (-4*π) := by
  have hs₀ : 0 < s := by linarith
  have hlog := log_le_sub_one_of_pos hs₀
  have hrate := mul_nonneg (show 0 ≤ 4*π-3 by linarith [pi_gt_d2])
    (sub_nonneg.mpr hs)
  calc
    _ = exp (3*log s + -4*π*s) := by
      rw [exp_add, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hs₀]
    _ ≤ _ := exp_le_exp.mpr (by linarith)

/-- The positive root governing the maximum of the fifth bracket term. -/
def complementaryPeakAbscissa : ℝ := (1 + sqrt (1+2*π^2))/(2*π)

theorem complementaryPeakAbscissa_root :
    2*π*complementaryPeakAbscissa^2 - 2*complementaryPeakAbscissa - π = 0 := by
  have h := sq_sqrt (show 0 ≤ 1+2*π^2 by positivity)
  calc
    _ = ((sqrt (1+2*π^2))^2 - (1+2*π^2))/(2*π) := by
      unfold complementaryPeakAbscissa
      field_simp [pi_ne_zero]
      ring
    _ = _ := by rw [h, sub_self, zero_div]

theorem complementaryPeakAbscissa_bounds :
    (7:ℝ)/8 < complementaryPeakAbscissa ∧ complementaryPeakAbscissa < 9/10 := by
  have hs := sq_sqrt (show 0 ≤ 1+2*π^2 by positivity)
  have he (a : ℝ) : (2*π*a-1)^2 - (1+2*π^2) =
      π * ((4*a^2-2)*π-4*a) := by ring
  have h₁ := he (7/8)
  have h₂ := he (9/10)
  have hs₁ : (2*π*(7/8)-1)^2 < sqrt (1+2*π^2)^2 := by
    rw [hs]
    have := mul_neg_of_pos_of_neg pi_pos (show (4*((7:ℝ)/8)^2-2)*π-4*(7/8) < 0 by
      linarith [pi_lt_d2])
    linarith
  have hs₂ : sqrt (1+2*π^2)^2 < (2*π*(9/10)-1)^2 := by
    rw [hs]
    have := mul_pos pi_pos (show 0 < (4*((9:ℝ)/10)^2-2)*π-4*(9/10) by
      linarith [pi_gt_d2])
    linarith
  unfold complementaryPeakAbscissa
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 2*π)).mpr
    by_contra! h
    have hm := pow_le_pow_left₀ (sqrt_nonneg (1+2*π^2))
      (show sqrt (1+2*π^2) ≤ 2*π*(7/8)-1 by linarith) 2
    exact (not_le_of_gt hs₁) hm
  · apply (div_lt_iff₀ (by positivity : 0 < 2*π)).mpr
    by_contra! h
    have hm := pow_le_pow_left₀ (show 0 ≤ 2*π*(9/10)-1 by linarith [pi_gt_d2])
      (show 2*π*(9/10)-1 ≤ sqrt (1+2*π^2) by linarith) 2
    exact (not_le_of_gt hs₂) hm

private theorem complementary_peak_exp_certificate : 230 < exp (1099/200) := by
  have h := sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1099:ℝ)/200) 10
  exact (show 230 < ∑ n ∈ Finset.range 10, ((1099:ℝ)/200)^n / n.factorial by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]).trans_le h

private theorem complementary_bracket_exp_certificate : 276480 < exp (314/25) := by
  have h := sum_le_exp_of_nonneg (by norm_num : 0 ≤ (314:ℝ)/25) 21
  exact (show 276480 < ∑ n ∈ Finset.range 21, ((314:ℝ)/25)^n / n.factorial by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]).trans_le h

private def complementaryPeakFunction (s : ℝ) : ℝ := exp (-2*π*s)*(2*s^2-1)

private theorem complementaryPeakFunction_hasDerivAt (s : ℝ) :
    HasDerivAt complementaryPeakFunction
      (-2*exp (-2*π*s)*(2*π*s^2-2*s-π)) s := by
  have h₁ := (((hasDerivAt_id s).const_mul (-2*π)).exp)
  have h₂ := (((hasDerivAt_id s).pow 2).const_mul 2).sub_const 1
  convert h₁.mul h₂ using 1
  · rfl
  · dsimp
    ring

/-- The exact global maximum on the positive axis of the fifth bracket term's factor. -/
theorem complementary_quadratic_exp_max :
    let s₀ := complementaryPeakAbscissa
    exp (-2*π*s₀)*(2*s₀^2-1) = (2*s₀/π)*exp (-2*π*s₀) ∧
    (∀ s : ℝ, 0 < s → exp (-2*π*s)*(2*s^2-1) ≤ (2*s₀/π)*exp (-2*π*s₀)) ∧
    (2*s₀/π)*exp (-2*π*s₀) < 1/400 := by
  let s₀ := complementaryPeakAbscissa
  have hs₀ : 0 < s₀ := by
    dsimp [s₀]
    linarith [complementaryPeakAbscissa_bounds.1]
  have hroot : 2*π*s₀^2-2*s₀-π = 0 := complementaryPeakAbscissa_root
  have hfactor (s : ℝ) : 2*π*s^2-2*s-π = 2*(s-s₀)*(π*(s+s₀)-1) := by
    linear_combination hroot
  have hfactorNonneg {s : ℝ} (hs : 0 < s) : 0 ≤ π*(s+s₀)-1 := by
    have hs₀' : (7:ℝ)/8 < s₀ := complementaryPeakAbscissa_bounds.1
    have := mul_le_mul_of_nonneg_left (show (7:ℝ)/8 ≤ s+s₀ by linarith) pi_pos.le
    linarith [pi_gt_d2]
  have hdiff : Differentiable ℝ complementaryPeakFunction :=
    fun s => (complementaryPeakFunction_hasDerivAt s).differentiableAt
  have hmono : MonotoneOn complementaryPeakFunction (Ioc 0 s₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs => by
        have hm := interior_subset hs
        rw [(complementaryPeakFunction_hasDerivAt s).deriv, hfactor]
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le)
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hm.2]) (hfactorNonneg hm.1))
  have hanti : AntitoneOn complementaryPeakFunction (Ici s₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs => by
        have hm := interior_subset hs
        rw [(complementaryPeakFunction_hasDerivAt s).deriv, hfactor]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le)
          (mul_nonneg (by linarith [show s₀ ≤ s from hm])
            (hfactorNonneg (hs₀.trans_le hm)))
  have hvalue : complementaryPeakFunction s₀ = (2*s₀/π)*exp (-2*π*s₀) := by
    unfold complementaryPeakFunction
    have h : 2*s₀^2-1 = 2*s₀/π := by
      apply (eq_div_iff pi_ne_zero).mpr
      linear_combination hroot
    rw [h, mul_comm]
  refine ⟨hvalue, ?_, ?_⟩
  · intro s hs
    change complementaryPeakFunction s ≤ _
    rw [← hvalue]
    have hmax : complementaryPeakFunction s ≤ complementaryPeakFunction s₀ := by
      by_cases h : s ≤ s₀
      · exact hmono ⟨hs,h⟩ ⟨hs₀,le_rfl⟩ h
      · exact hanti (mem_Ici.mpr (le_refl s₀)) (mem_Ici.mpr (le_of_not_ge h)) (le_of_not_ge h)
    exact hmax
  · have hπs := mul_lt_mul_of_pos_left complementaryPeakAbscissa_bounds.1 pi_pos
    have hexp : 230 < exp (2*π*s₀) :=
      complementary_peak_exp_certificate.trans
        (exp_lt_exp.mpr (by linarith [pi_gt_d2]))
    calc
      _ ≤ ((90:ℝ)/157)*(1/230) := by
        apply mul_le_mul
        · apply (div_le_iff₀ pi_pos).mpr
          linarith [complementaryPeakAbscissa_bounds.2, pi_gt_d2]
        · rw [show -2*π*s₀ = -(2*π*s₀) by ring, exp_neg, one_div]
          exact inv_anti₀ (by norm_num) hexp.le
        · positivity
        · norm_num
      _ < _ := by norm_num

/-- The third-degree geometric factor on the side where it is positive. -/
theorem complementary_cubic_geometry_bound {s : ℝ} (hs : 1/sqrt 2 ≤ s) :
    s * max (1-s^2) 0 ≤ 1/(2*sqrt 2) := by
  let a : ℝ := 1/sqrt 2
  have hsqrt : 0 < sqrt 2 := by positivity
  have hsqrtSq : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have ha₀ : 0 ≤ a := by positivity
  have ha₂ : a^2 = 1/2 := by
    simp [a, hsqrtSq]
  have ha : a ≤ s := hs
  have hb : 1/(2*sqrt 2) = a/2 := by unfold a; ring
  by_cases hs₁ : s ≤ 1
  · have hs₀ := ha₀.trans ha
    have hpos : 0 ≤ 1-s^2 :=
      sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hs₀ hs₁ 2)
    rw [max_eq_left hpos, hb]
    have hs₂ := pow_le_pow_left₀ ha₀ ha 2
    have hsa := mul_le_mul_of_nonneg_right ha ha₀
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
      (show 1 - s^2 - s*a - a^2 ≤ 0 by nlinarith)
    calc
      _ ≤ a*(1-a^2) := by nlinarith only [hh]
      _ = _ := by rw [ha₂]; ring
  · have hs₁' : 1 ≤ s := le_of_not_ge hs₁
    have hpos : 1 ≤ s^2 := by
      simpa using pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) hs₁' 2
    rw [max_eq_right (sub_nonpos.mpr hpos), mul_zero]
    positivity

/-- The first lower bound in the complementary-side sign certificate, after division by the period. -/
theorem axisXiZero_complement_first_bound {u : ℝ} (hu : 0 < u)
    (hr : axisComplementNome u < 51/500) (hy : axisComplementNome u^2 < 1/96)
    (hs : 1/sqrt 2 < axisPeriod u) :
    let s := axisPeriod u
    let r := axisComplementNome u
    nomePi r^3 * axisATwo u * axisXiZero u / s ≥
      48*nomePi r^3/π^3 - 3*nomePiOne r* |nomePiTwo r| *s*max (s^2-1) 0 -
        (6/π)* |nomePiTwo r| *(2*s^2-1) -
        (1/4)*((thetaThreeNome r^4+thetaFourNome r^4)*thetaTwoNome r^8)*s*max (1-s^2) 0 := by
  let s := axisPeriod u
  let r := axisComplementNome u
  let p := nomePi r
  let p₁ := nomePiOne r
  let p₂ := nomePiTwo r
  let B := (thetaThreeNome r^4 + thetaFourNome r^4)*thetaTwoNome r^8
  have hr₀ : 0 < r := exp_pos _
  have hs₀ : 0 < s := (show 0 < 1/sqrt (2:ℝ) by positivity).trans hs
  obtain ⟨hp₀,hp,hp₁,_,hp₂,_,_⟩ := nome_complement_bounds hr₀ hr hy
  have hB : 0 ≤ B := by unfold B; positivity
  have hp₀' : 0 ≤ p := (show (0:ℝ) ≤ 19/20 by norm_num).trans hp₀
  have hs₂ : (1:ℝ)/2 < s^2 := by
    have hleft : 0 ≤ 1/sqrt (2:ℝ) := by positivity
    have hs₂ := pow_lt_pow_left₀ hs hleft two_ne_zero
    simpa only [div_pow, one_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using hs₂
  have h₂ : 0 ≤ (6/π^2)*p^2*p₁*(6*s^2-1)/s :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) hs₀.le
  have h₃ : 0 ≤ (3/π)*p*p₁^2*(2*s^2-1) :=
    mul_nonneg (by positivity) (by linarith)
  have h₄ : 3*p₁*(-p₂)*s*(s^2-1) ≤ 3*p₁*(-p₂)*s*max (s^2-1) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h₅ : (6/π)*p*(-p₂)*(2*s^2-1) ≤ (6/π)*(-p₂)*(2*s^2-1) := by
    convert (mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (6/π)*(-p₂)*(2*s^2-1) from mul_nonneg (by positivity) (by linarith))) using 1 <;> ring
  have h₆ : (1/4)*p^3*B*s*(1-s^2) ≤ (1/4)*B*s*max (1-s^2) 0 := by
    calc
      _ ≤ (1/4)*p^3*B*s*max (1-s^2) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ _ := by
        have hpow : p^3 ≤ 1 := by simpa using pow_le_pow_left₀ hp₀' hp 3
        convert (mul_le_mul_of_nonneg_right hpow
          (show 0 ≤ (1/4)*B*s*max (1-s^2) 0 by positivity)) using 1 <;> ring
  have hformula : p^3*axisATwo u*axisXiZero u/s =
      48*p^3/π^3 + (6/π^2)*p^2*p₁*(6*s^2-1)/s + (3/π)*p*p₁^2*(2*s^2-1) -
        3*p₁*(-p₂)*s*(s^2-1) - (6/π)*p*(-p₂)*(2*s^2-1) -
        (1/4)*p^3*B*s*(1-s^2) := by
    have hf := axisXiZero_nome_formula hu
    dsimp only at hf
    rw [show p^3 * axisATwo u * axisXiZero u = _ from hf]
    unfold nomeComplementBracket p p₁ p₂ B r s
    field_simp [pi_ne_zero, show axisPeriod u ≠ 0 from hs₀.ne']
    ring
  change _ ≤ p^3*axisATwo u*axisXiZero u/s
  rw [hformula, abs_of_neg (by linarith : p₂ < 0)]
  linarith

/-- The comparison of the second lower bound with the rational sign certificate. -/
theorem complementary_sign_numeric :
    48*(19/20 : ℝ)^3/π^3 > 13/10 ∧
    3*32*72*exp (-4*π) < 1/40 ∧
    (6/π)*(72/400) < 7/20 ∧
    (750:ℝ)/(4*96*2*sqrt 2) < 7/10 := by
  constructor
  · rw [gt_iff_lt, lt_div_iff₀ (by positivity : 0 < π^3)]
    have hπ := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num : (3:ℕ) ≠ 0)
    linarith
  constructor
  · have hexp : 276480 < exp (4*π) :=
      complementary_bracket_exp_certificate.trans (exp_lt_exp.mpr (by linarith [pi_gt_d2]))
    rw [show -4*π = -(4*π) by ring, exp_neg, ← one_div, ← mul_div_assoc, mul_one,
      div_lt_iff₀ (exp_pos _)]
    linarith
  constructor
  · rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    linarith [pi_gt_d2]
  · rw [div_lt_iff₀ (by positivity : 0 < (4:ℝ)*96*2*sqrt 2)]
    have hsqrt : (7:ℝ)/5 < sqrt 2 := by
      by_contra! h
      have hsq := pow_le_pow_left₀ (sqrt_nonneg (2:ℝ)) h 2
      rw [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))] at hsq
      norm_num at hsq
    linarith

/-- Both lower comparisons and the final rational sign in B.5. -/
theorem axisXiZero_complement_certificate {u : ℝ} (hu : 0 < u)
    (hr : axisComplementNome u < 51/500) (hy : axisComplementNome u^2 < 1/96)
    (hs : 1/sqrt 2 < axisPeriod u) :
    let s := axisPeriod u
    let r := axisComplementNome u
    0 < (13/10:ℝ)-1/40-7/20-7/10 ∧
    (13/10:ℝ)-1/40-7/20-7/10 <
      48*(19/20)^3/π^3 - 3*32*72*exp (-4*π) - (6/π)*(72/400) - 750/(4*96*2*sqrt 2) ∧
    48*(19/20)^3/π^3 - 3*32*72*exp (-4*π) - (6/π)*(72/400) - 750/(4*96*2*sqrt 2) ≤
      48*nomePi r^3/π^3 - 3*nomePiOne r* |nomePiTwo r| *s*max (s^2-1) 0 -
        (6/π)* |nomePiTwo r| *(2*s^2-1) -
        (1/4)*((thetaThreeNome r^4+thetaFourNome r^4)*thetaTwoNome r^8)*s*max (1-s^2) 0 ∧
    48*nomePi r^3/π^3 - 3*nomePiOne r* |nomePiTwo r| *s*max (s^2-1) 0 -
        (6/π)* |nomePiTwo r| *(2*s^2-1) -
        (1/4)*((thetaThreeNome r^4+thetaFourNome r^4)*thetaTwoNome r^8)*s*max (1-s^2) 0 ≤
      nomePi r^3 * axisATwo u * axisXiZero u / s := by
  let s := axisPeriod u
  let r := axisComplementNome u
  let p := nomePi r
  let p₁ := nomePiOne r
  let p₂ := nomePiTwo r
  let B := (thetaThreeNome r^4 + thetaFourNome r^4)*thetaTwoNome r^8
  let y := r^2
  have hr₀ : 0 < r := exp_pos _
  have hy₀ : 0 ≤ y := sq_nonneg r
  have hs₀ : 0 < s := (show 0 < 1/sqrt (2:ℝ) by positivity).trans hs
  obtain ⟨hp₀,_,hp₁,hp₁',hp₂,hp₂',hB⟩ := nome_complement_bounds hr₀ hr hy
  change 19/20 ≤ p at hp₀
  change 0 < p₁ at hp₁
  change p₁ ≤ 32*y at hp₁'
  change 0 < -p₂ at hp₂
  change -p₂ ≤ 72*y at hp₂'
  change B ≤ 750*y at hB
  have hy_exp : y = exp (-2*π*s) := by
    unfold y r axisComplementNome
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  have hy_exp₂ : y^2 = exp (-4*π*s) := by
    rw [hy_exp, ← exp_nat_mul]
    push_cast
    congr 1
    ring
  have hs₂ : (1:ℝ)/2 < s^2 := by
    have ht := pow_lt_pow_left₀ hs (by positivity : 0 ≤ 1/sqrt (2:ℝ)) two_ne_zero
    simpa only [div_pow, one_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using ht
  have hfirst : 48*(19/20:ℝ)^3/π^3 ≤ 48*p^3/π^3 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp₀ 3) (by norm_num)) (by positivity)
  have hcubic : y^2*s*max (s^2-1) 0 ≤ exp (-4*π) := by
    by_cases ht : 1 ≤ s
    · have hz : 0 ≤ s^2-1 :=
        sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) ht 2)
      rw [max_eq_left hz]
      calc
        _ ≤ y^2*s*s^2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = s^3*exp (-4*π*s) := by rw [hy_exp₂]; ring
        _ ≤ _ := complementary_cubic_exp_bound ht
    · have hz : s^2-1 ≤ 0 :=
        sub_nonpos.mpr (by simpa using pow_le_pow_left₀ hs₀.le (le_of_not_ge ht) 2)
      rw [max_eq_right hz, mul_zero]
      positivity
  have hfourth : 3*p₁*(-p₂)*s*max (s^2-1) 0 ≤ 3*32*72*exp (-4*π) := by
    have hh := mul_le_mul hp₁' hp₂' hp₂.le (show 0 ≤ 32*y from mul_nonneg (by norm_num) hy₀)
    calc
      _ ≤ 3*((32*y)*(72*y))*s*max (s^2-1) 0 := by
        convert mul_le_mul_of_nonneg_right hh
          (show 0 ≤ 3*s*max (s^2-1) 0 by positivity) using 1 <;> ring
      _ = (3*32*72)*(y^2*s*max (s^2-1) 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcubic (by norm_num)
  have hquad : y*(2*s^2-1) ≤ (1:ℝ)/400 := by
    rw [hy_exp]
    exact ((complementary_quadratic_exp_max.2.1 s hs₀).trans_lt
      complementary_quadratic_exp_max.2.2).le
  have hfifth : (6/π)*(-p₂)*(2*s^2-1) ≤ (6/π)*(72/400) := by
    calc
      _ ≤ (6/π)*(72*y)*(2*s^2-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₂' (by positivity)) (by linarith)
      _ = (6/π)*(72*(y*(2*s^2-1))) := by ring
      _ ≤ _ := by
        simpa only [div_eq_mul_inv, one_mul] using
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad (by norm_num))
            (show 0 ≤ 6/π by positivity))
  have hsixth : (1/4)*B*s*max (1-s^2) 0 ≤ (750:ℝ)/(4*96*2*sqrt 2) := by
    calc
      _ ≤ (1/4)*(750*y)*(s*max (1-s^2) 0) := by
        convert mul_le_mul_of_nonneg_right hB
          (show 0 ≤ (1/4)*s*max (1-s^2) 0 by positivity) using 1 <;> ring
      _ ≤ (1/4)*(750/96)*(1/(2*sqrt 2)) := by
        have hy' : y ≤ 1/96 := hy.le
        apply mul_le_mul
        · rw [show (750:ℝ)/96 = 750*(1/96) by norm_num]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy' (by norm_num)) (by norm_num)
        · exact complementary_cubic_geometry_bound hs.le
        · positivity
        · norm_num
      _ = _ := by ring
  refine ⟨by norm_num, ?_, ?_, axisXiZero_complement_first_bound hu hr hy hs⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := complementary_sign_numeric
    linarith
  · change _ ≤ 48*p^3/π^3 - 3*p₁* |p₂| *s*max (s^2-1) 0 -
      (6/π)* |p₂| *(2*s^2-1) - (1/4)*B*s*max (1-s^2) 0
    rw [abs_of_neg (by linarith : p₂ < 0)]
    linarith

/-- Positivity of the base kernel in the complementary domain used in §6.3. -/
theorem axisXiZero_pos_of_nome_range {u : ℝ} (hu : 0 < u)
    (hr : axisComplementNome u < 51/500) (hy : axisComplementNome u^2 < 1/96)
    (hs : 1/sqrt 2 < axisPeriod u) :
    0 < axisXiZero u := by
  have hs₀ : 0 < axisPeriod u := (show 0 < 1/sqrt (2:ℝ) by positivity).trans hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := axisXiZero_complement_certificate hu hr hy hs
  have hprod := (lt_div_iff₀ hs₀).mp (((h₁.trans h₂).trans_le h₃).trans_le h₄)
  exact pos_of_mul_pos_right (by simpa only [zero_mul] using hprod)
    (mul_nonneg (pow_nonneg (nomePi_pos hu).le 3) (axisA_pos hu).2.le)

end
end PersymmetricExtremals.Chains.SineContinuum
