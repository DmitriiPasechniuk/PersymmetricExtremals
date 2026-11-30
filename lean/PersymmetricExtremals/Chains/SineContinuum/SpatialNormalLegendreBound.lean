import PersymmetricExtremals.Chains.SineContinuum.LegendreOrthogonality
import PersymmetricExtremals.Chains.SineContinuum.LegendreSymmetry
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial Real Set

noncomputable section

private theorem shifted_zero_eq_one : shifted 0=1 := by
  ext n
  cases n with
  | zero => simp [shifted_coeff]
  | succ n => simp [shifted_coeff,coeff_one,Nat.choose_eq_zero_of_lt (Nat.succ_pos n)]

@[simp]
theorem spatialNormal_legendreValue_zero : legendreValue 0=fun _ => 1 := by
  funext q
  simp [legendreValue,shifted_zero_eq_one]

private theorem spatialNormal_legendreValue_at_zero (j : ℕ) : legendreValue j 0=1 := by
  rw [legendreValue,← coeff_zero_eq_eval_zero,shifted_coeff]
  simp

private theorem spatialNormal_legendre_le_one_left (j : ℕ) {p : ℝ}
    (hp : p∈Icc (0:ℝ) (1/2)) : ‖legendreValue j p‖ ≤ 1 := by
  rcases j.eq_zero_or_pos with rfl|hj
  · simp [legendreValue,shifted_zero_eq_one]
  let degree : ℝ := (j:ℝ)*(j+1)
  have hj' : (0:ℝ)<j := by exact_mod_cast hj
  have hDegree : 0<degree := by dsimp only [degree]; positivity
  let L := legendreValue j
  let L' (q : ℝ) := (shifted j).derivative.eval q
  let H (q : ℝ) := (L q)^2+q*(1-q)*(L' q)^2/degree
  have hD (q : ℝ) : HasDerivAt H ((2*q-1)*(L' q)^2/degree) q := by
    have hL : HasDerivAt L (L' q) q := (shifted j).hasDerivAt q
    have hL' := (shifted j).derivative.hasDerivAt q
    have hq := (hasDerivAt_id q).mul ((hasDerivAt_id q).const_sub 1)
    have h := (hL.pow 2).add ((hq.mul (hL'.pow 2)).div_const degree)
    apply h.congr_deriv
    simp only [Pi.pow_apply,Pi.mul_apply,id_eq,one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    dsimp only [L,L',degree,legendreValue]
    field_simp [hDegree.ne']
    linear_combination 2*((shifted j).derivative.eval q)*shifted_ode j q
  have hC : Continuous H := continuous_iff_continuousAt.mpr fun q => (hD q).continuousAt
  have hMono := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) (1/2)) hC.continuousOn
    (fun q _ => (hD q).differentiableAt.differentiableWithinAt) (by
      rw [interior_Icc]
      intro q hq
      rw [(hD q).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hq.2]) (sq_nonneg _)) hDegree.le)
  have hHp : H p≤H 0 := hMono ⟨le_rfl,by norm_num⟩ hp hp.1
  have h0 : H 0=1 := by simp [H,L,spatialNormal_legendreValue_at_zero]
  have hP : (L p)^2≤H p := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (mul_nonneg hp.1 (by linarith [hp.2])) (sq_nonneg _)) hDegree.le)
  rw [h0] at hHp
  exact (sq_le_one_iff_abs_le_one (L p)).mp (hP.trans hHp)

/-- The Legendre polynomials in the parameter coordinate have absolute value at most one. -/
theorem spatialNormal_legendre_norm_le_one (j : ℕ) {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    ‖legendreValue j p‖≤1 := by
  by_cases h : p≤1/2
  · exact spatialNormal_legendre_le_one_left j ⟨hp.1,h⟩
  · have hp' : 1-p∈Icc (0:ℝ) (1/2) := ⟨sub_nonneg.mpr hp.2,by linarith⟩
    have hr := shifted_reflect j p
    change legendreValue j (1-p)=(-1:ℝ)^j*legendreValue j p at hr
    have hb := spatialNormal_legendre_le_one_left j hp'
    rwa [hr,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hb

end
end PersymmetricExtremals.Chains.SineContinuum
