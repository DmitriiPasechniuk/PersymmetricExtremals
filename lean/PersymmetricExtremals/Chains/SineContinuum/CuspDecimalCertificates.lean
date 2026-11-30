import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PersymmetricExtremals.Chains.SineContinuum.CuspCoefficientExact
import PersymmetricExtremals.Chains.SineContinuum.CuspConstantValues

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Finset
open scoped Real

noncomputable section

private theorem cuspExpQuarter_certified :
    2.19328005073801 < Real.exp (π/4) ∧ Real.exp (π/4) < 2.19328005073802 := by
  let l : ℝ := 0.7853981633974483
  let u : ℝ := 0.7853981633974484
  have hl : l < π/4 := by dsimp [l]; linarith [Real.pi_gt_d20]
  have hu : π/4 < u := by dsimp [u]; linarith [Real.pi_lt_d20]
  have hr₁ := Real.exp_approx_end 17 18 l rfl (by norm_num [l])
  have hr₂ := Real.exp_approx_end 17 18 u rfl (by norm_num [u])
  rw [abs_sub_le_iff] at hr₁ hr₂
  have hL := hr₁.2
  have hU := hr₂.1
  norm_num [l,u,Real.expNear,Finset.sum_range_succ,Nat.factorial] at hL hU
  refine ⟨lt_trans ?_ (Real.exp_lt_exp.mpr hl),lt_trans (Real.exp_lt_exp.mpr hu) ?_⟩
  · dsimp only [l] at *
    linarith only [hL]
  · dsimp only [u] at *
    linarith only [hU]

private theorem cuspExpNegPi_certified :
    0.043213918263771 ≤ Real.exp (-π) ∧ Real.exp (-π) ≤ 0.043213918263774 := by
  have h := cuspExpQuarter_certified
  have he : Real.exp (-π) = (Real.exp (π/4)^4)⁻¹ := by
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [he]
  have hL : (2.19328005073801:ℝ)^4 ≤ Real.exp (π/4)^4 :=
    pow_le_pow_left₀ (by norm_num) h.1.le _
  have hU : Real.exp (π/4)^4 ≤ (2.19328005073802:ℝ)^4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h.2.le _
  exact ⟨(by norm_num : (0.043213918263771:ℝ) ≤ ((2.19328005073802:ℝ)^4)⁻¹).trans
      (inv_anti₀ (by positivity) hU),
    (inv_anti₀ (by norm_num) hL).trans
      (by norm_num : ((2.19328005073801:ℝ)^4)⁻¹ ≤ 0.043213918263774)⟩

private def cuspBracketAt (p : ℝ) (n : ℕ) : ℝ :=
  1/(2*p*n)+1/(p^2*(n:ℝ)^2)+3/(2*p^3*(n:ℝ)^3)+3/(2*p^4*(n:ℝ)^4)

private theorem cuspBracketAt_antitone {p q : ℝ} (hp : 0 < p) (hpq : p≤q)
    {n : ℕ} (hn : 0 < n) : cuspBracketAt q n ≤ cuspBracketAt p n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold cuspBracketAt
  gcongr

private theorem cuspFastTerm_enclosure (n : ℕ) (hn : 0<n) :
    0.043213918263771^n*cuspBracketAt 3.14159265358979323847 n ≤
        Real.exp (-π*(n:ℝ))*cuspFastBracket n ∧
    Real.exp (-π*(n:ℝ))*cuspFastBracket n ≤
        0.043213918263774^n*cuspBracketAt 3.14159265358979323846 n := by
  have he : Real.exp (-π*(n:ℝ)) = Real.exp (-π)^n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  have HB : cuspFastBracket n = cuspBracketAt π n := rfl
  have hπ₁ := cuspBracketAt_antitone Real.pi_pos Real.pi_lt_d20.le hn
  have hπ₂ := cuspBracketAt_antitone (by norm_num : (0:ℝ)<3.14159265358979323846)
    Real.pi_gt_d20.le hn
  have h := cuspExpNegPi_certified
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.043213918263771) h.1 n
  have h₂ := pow_le_pow_left₀ (Real.exp_pos _).le h.2 n
  constructor
  · rw [HB]
    exact mul_le_mul h₁ hπ₁ (by unfold cuspBracketAt; positivity) (by positivity)
  · rw [HB]
    exact mul_le_mul h₂ hπ₂ (by unfold cuspBracketAt; positivity) (by positivity)

private def cuspMellinFive : ℝ :=
  Real.exp (-π*1)*cuspFastBracket 1 - 12*(Real.exp (-π*3)*cuspFastBracket 3) +
    54*(Real.exp (-π*5)*cuspFastBracket 5) - 88*(Real.exp (-π*7)*cuspFastBracket 7) -
    99*(Real.exp (-π*9)*cuspFastBracket 9)

private theorem cuspMellinFive_certified :
    0.01394831530961 < cuspMellinFive ∧ cuspMellinFive < 0.01394831530962 := by
  obtain ⟨h1l,h1u⟩ := cuspFastTerm_enclosure 1 (by decide)
  obtain ⟨h3l,h3u⟩ := cuspFastTerm_enclosure 3 (by decide)
  obtain ⟨h5l,h5u⟩ := cuspFastTerm_enclosure 5 (by decide)
  obtain ⟨h7l,h7u⟩ := cuspFastTerm_enclosure 7 (by decide)
  obtain ⟨h9l,h9u⟩ := cuspFastTerm_enclosure 9 (by decide)
  norm_num [cuspBracketAt] at h1l h1u h3l h3u h5l h5u h7l h7u h9l h9u
  unfold cuspMellinFive
  norm_num
  exact ⟨by linarith only [h1l,h3u,h5l,h7u,h9u],
    by linarith only [h1u,h3l,h5u,h7l,h9l]⟩

private theorem cuspFastSummand_first_five :
    (∑ k ∈ range 5, cuspFastSummand k) = (64*(cuspMellinFive:ℂ)) := by
  obtain ⟨h₁,h₃,h₅,h₇,h₉⟩ := cuspCoefficient_first_five
  norm_num [Finset.sum_range_succ,cuspFastSummand,h₁,h₃,h₅,h₇,h₉,cuspMellinFive,
    ofReal_add,ofReal_sub,ofReal_mul]
  ring

private theorem cuspReMellinTwo_certified :
    0.01394831530945 < (cuspM 2).re ∧ (cuspM 2).re < 0.01394831530978 := by
  have h := cuspFastSummand_truncation_error
  rw [cuspFastSummand_first_five,
    show (1/4+64*cuspM 2)-(1/4+64*(cuspMellinFive:ℂ)) =
      64*(cuspM 2-(cuspMellinFive:ℂ)) by ring,
    norm_mul,norm_ofNat] at h
  have h₀ : ‖cuspM 2-(cuspMellinFive:ℂ)‖ < (1/10^11:ℝ)/64 :=
    (lt_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using h)
  have hRe := (abs_re_le_norm (cuspM 2-(cuspMellinFive:ℂ))).trans_lt h₀
  rw [sub_re,ofReal_re,abs_lt] at hRe
  exact ⟨by linarith only [hRe.1,cuspMellinFive_certified.1],
    by linarith only [hRe.2,cuspMellinFive_certified.2]⟩

private theorem cuspMellinTwo_im_zero : (cuspM 2).im = 0 := by
  have h := congrArg Complex.im cSin_eq_fourth_add_mellin
  norm_num [Complex.add_im,Complex.mul_im,Complex.div_im] at h
  linarith

private theorem cuspL_two_as_real :
    cuspL 2 = ((4*π^2*(cuspM 2).re:ℝ):ℂ) := by
  have hΓ : Gamma 2 = 1 := by simp
  rw [cuspL,hΓ,cpow_ofNat,div_one,
    show (2*(π:ℂ))^2 = ((4*π^2:ℝ):ℂ) by push_cast; ring]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,cuspMellinTwo_im_zero]

private theorem cuspL_twisted_three_as_real :
    cuspLTwist 3 = ((4*π^3*(cuspM 2).re:ℝ):ℂ) := by
  rw [cuspLTwist_three_eq_pi_mul_two,cuspL_two_as_real,← ofReal_mul]
  congr 1
  ring

theorem cuspL_two_decimal :
    (cuspL 2).im = 0 ∧ 0.5506574166 ≤ (cuspL 2).re ∧ (cuspL 2).re < 0.5506574167 := by
  rw [cuspL_two_as_real,ofReal_im,ofReal_re]
  have hM := cuspReMellinTwo_certified
  have h₁ : 4*(3.14159265358979323846:ℝ)^2*0.01394831530945 ≤ 4*π^2*(cuspM 2).re := by
    gcongr
    · exact Real.pi_gt_d20.le
    · exact hM.1.le
  have h₂ : 4*π^2*(cuspM 2).re ≤ 4*(3.14159265358979323847:ℝ)^2*0.01394831530978 := by
    gcongr
    · exact (lt_trans (by norm_num) hM.1).le
    · exact Real.pi_lt_d20.le
    · exact hM.2.le
  exact ⟨rfl, (by norm_num : (0.5506574166:ℝ) ≤
    4*(3.14159265358979323846:ℝ)^2*0.01394831530945).trans h₁,
    h₂.trans_lt (by norm_num)⟩

theorem cuspLTwist_three_decimal :
    (cuspLTwist 3).im = 0 ∧ 1.729941294 ≤ (cuspLTwist 3).re ∧ (cuspLTwist 3).re < 1.729941295 := by
  rw [cuspL_twisted_three_as_real,ofReal_im,ofReal_re]
  have hM := cuspReMellinTwo_certified
  have h₁ : 4*(3.14159265358979323846:ℝ)^3*0.01394831530945 ≤ 4*π^3*(cuspM 2).re := by
    gcongr
    · exact Real.pi_gt_d20.le
    · exact hM.1.le
  have h₂ : 4*π^3*(cuspM 2).re ≤ 4*(3.14159265358979323847:ℝ)^3*0.01394831530978 := by
    gcongr
    · exact (lt_trans (by norm_num) hM.1).le
    · exact Real.pi_lt_d20.le
    · exact hM.2.le
  exact ⟨rfl, (by norm_num : (1.729941294:ℝ) ≤
    4*(3.14159265358979323846:ℝ)^3*0.01394831530945).trans h₁,
    h₂.trans_lt (by norm_num)⟩

theorem cuspCsin_decimal : 1.142692179 ≤ cSin ∧ cSin < 1.142692180 := by
  have h := congrArg Complex.re cSin_eq_fourth_add_mellin
  have hM := cuspReMellinTwo_certified
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re] at h
  exact ⟨by linarith only [h,hM.1],by linarith only [h,hM.2]⟩

end
end PersymmetricExtremals.Chains.SineContinuum
