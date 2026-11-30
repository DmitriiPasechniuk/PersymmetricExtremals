import PersymmetricExtremals.Chains.SineContinuum.CuspThetaOneDerivative
import PersymmetricExtremals.Chains.SineContinuum.CuspComplexThetaLimits

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Set
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable section

def cuspThetaOneNormalized (τ : ℂ) : ℂ := jacobiTheta₂' ((τ+1)/2) τ / ((π:ℂ)*I)

theorem cuspThetaOneDerivative_factor {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneDerivative τ = Complex.exp (π*I*τ/4)*cuspThetaOneNormalized τ := by
  rw [cuspThetaOneDerivative_formula hτ,cuspThetaOneNormalized,mul_div_assoc]
  rfl

private def cuspThetaOneTerm (n : ℕ) (τ : ℂ) : ℂ :=
  ((2*(2*(n:ℝ)+1):ℝ):ℂ)*(-1:ℂ)^n*Complex.exp (π*I*((n:ℂ)^2+n)*τ)

private theorem cuspThetaOne_term_integer (n : ℤ) (τ : ℂ) :
    jacobiTheta₂'_term n ((τ+1)/2) τ / ((π:ℂ)*I) =
      2*(n:ℂ)*(-1:ℂ)^n*Complex.exp (π*I*((n:ℂ)^2+n)*τ) := by
  rw [jacobiTheta₂'_term,jacobiTheta₂_term,
    show (2:ℂ)*π*I*(n:ℂ)*((τ+1)/2)+π*I*(n:ℂ)^2*τ =
      (n:ℂ)*(π*I)+π*I*((n:ℂ)^2+n)*τ by ring,
    Complex.exp_add,Complex.exp_int_mul,Complex.exp_pi_mul_I]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero,I_ne_zero]

private theorem cuspThetaOneNormalized_series {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneNormalized τ = ∑' n : ℕ, cuspThetaOneTerm n τ := by
  have h := (hasSum_jacobiTheta₂'_term ((τ+1)/2) hτ).mul_right (((π:ℂ)*I)⁻¹)
  have h₁ : HasSum (fun n : ℤ => jacobiTheta₂'_term n ((τ+1)/2) τ / ((π:ℂ)*I))
      (cuspThetaOneNormalized τ) := by
    simpa only [div_eq_mul_inv,cuspThetaOneNormalized] using h
  refine ((h₁.nat_add_neg_add_one).congr_fun (fun n => ?_)).tsum_eq.symm
  rw [cuspThetaOne_term_integer,cuspThetaOne_term_integer,cuspThetaOneTerm,zpow_natCast,
    show (-1:ℂ)^(-(↑n+1:ℤ)) = -(-1:ℂ)^n by
      rw [zpow_neg,zpow_add₀ (by norm_num),zpow_one,zpow_natCast,mul_inv_rev,inv_neg,inv_one,
        ← inv_pow,inv_neg,inv_one,neg_one_mul]]
  push_cast
  rw [show (-((n:ℂ)+1))^2+-((n:ℂ)+1) = (n:ℂ)^2+n by ring]
  ring

theorem cuspThetaOneDerivative_T {τ : ℂ} (hτ : 0 < τ.im) :
    cuspThetaOneDerivative (τ+1) = Complex.exp (π*I/4)*cuspThetaOneDerivative τ := by
  have hτ' : 0 < (τ+1).im := by simpa
  have hNorm : cuspThetaOneNormalized (τ+1) = cuspThetaOneNormalized τ := by
    rw [cuspThetaOneNormalized_series hτ',cuspThetaOneNormalized_series hτ]
    apply tsum_congr
    intro n
    obtain ⟨k,hk⟩ := Nat.even_mul_succ_self n
    have hC : (n:ℂ)^2+n=2*(k:ℂ) := by exact_mod_cast (show n^2+n=2*k by nlinarith)
    unfold cuspThetaOneTerm
    rw [show (π:ℂ)*I*((n:ℂ)^2+n)*(τ+1) =
      π*I*((n:ℂ)^2+n)*τ+π*I*((n:ℂ)^2+n)*1 by ring,Complex.exp_add,hC,
      show (π:ℂ)*I*(2*(k:ℂ))*1 = (k:ℂ)*(2*π*I) by ring]
    have hE := Complex.exp_int_mul_two_pi_mul_I (k:ℤ)
    push_cast at hE
    rw [hE,mul_one]
  rw [cuspThetaOneDerivative_factor hτ',cuspThetaOneDerivative_factor hτ,hNorm,
    show (π:ℂ)*I*(τ+1)/4=(π*I*τ/4)+(π*I/4) by ring,Complex.exp_add]
  ring

private theorem cuspThetaOneExp_norm (a : ℝ) (τ : ℂ) :
    ‖Complex.exp (π*I*(a:ℂ)*τ)‖ = Real.exp (-π*a*τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]

private theorem cuspThetaOneTerm_norm (n : ℕ) (τ : ℂ) :
    ‖cuspThetaOneTerm n τ‖ =
      (2*(2*(n:ℝ)+1))*Real.exp (-π*((n:ℝ)^2+n)*τ.im) := by
  unfold cuspThetaOneTerm
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  congr 1
  rw [show (n:ℂ)^2+n = (((n:ℝ)^2+n:ℝ):ℂ) by push_cast; rfl,cuspThetaOneExp_norm]

private def cuspThetaOneBound (d : ℝ) (n : ℕ) : ℝ :=
  2*(2*(n:ℝ)+1)*Real.exp (-π*d*n)

private theorem cuspThetaOneBound_summable {d : ℝ} (hd : 0<d) :
    Summable (cuspThetaOneBound d) := by
  have ε : 0 < π*d := by positivity
  have h₁ := (Real.summable_pow_mul_exp_neg_nat_mul 1 ε).mul_left 4
  have h₀ := (Real.summable_pow_mul_exp_neg_nat_mul 0 ε).mul_left 2
  convert h₁.add h₀ using 1
  funext n
  simp only [cuspThetaOneBound,pow_one,pow_zero,one_mul,neg_mul]
  ring

private theorem cuspThetaOneTerm_le_bound {d : ℝ} (hd : 0 < d) (n : ℕ) (τ : ℂ)
    (hτ : d ≤ τ.im) : ‖cuspThetaOneTerm n τ‖ ≤ cuspThetaOneBound d n := by
  rw [cuspThetaOneTerm_norm,cuspThetaOneBound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hτ (show 0 ≤ π*((n:ℝ)^2+n) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (show (n:ℝ)≤(n:ℝ)^2+n by nlinarith [sq_nonneg (n:ℝ)])
    (mul_nonneg Real.pi_pos.le hd.le)
  nlinarith only [h₁,h₂]

theorem cuspThetaOneDerivative_differentiableAt {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ cuspThetaOneDerivative τ := by
  let d := τ.im/2
  have hd : 0 < d := by dsimp [d]; positivity
  let U := {w : ℂ | d < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : τ∈U := by dsimp [U,d]; linarith
  have hNorm : DifferentiableOn ℂ cuspThetaOneNormalized U := by
    have hh : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, cuspThetaOneTerm n w) U := by
      refine differentiableOn_tsum_of_summable_norm (cuspThetaOneBound_summable hd) ?_ hU
        (fun n w hw => cuspThetaOneTerm_le_bound hd n w hw.le)
      intro n w _
      unfold cuspThetaOneTerm
      fun_prop
    exact hh.congr fun w hw => cuspThetaOneNormalized_series (hd.trans hw)
  have he : DifferentiableOn ℂ (fun w : ℂ => Complex.exp (π*I*w/4)) U :=
    (show Differentiable ℂ (fun w : ℂ => Complex.exp (π*I*w/4)) by fun_prop).differentiableOn
  have hh : DifferentiableOn ℂ cuspThetaOneDerivative U :=
    (he.mul hNorm).congr fun w hw => cuspThetaOneDerivative_factor (hd.trans hw)
  exact (hh τ hτU).differentiableAt (hU.mem_nhds hτU)

theorem cuspThetaOneNormalized_limit :
    Tendsto (fun τ : ℍ => cuspThetaOneNormalized τ) atImInfty (𝓝 2) := by
  have h : Tendsto (fun τ : ℍ => ∑' n : ℕ, cuspThetaOneTerm n τ) atImInfty
      (𝓝 (∑' n : ℕ, if n=0 then (2:ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (cuspThetaOneBound_summable zero_lt_one) ?_ ?_
    · intro n
      rcases n.eq_zero_or_pos with rfl|hn
      · simp [cuspThetaOneTerm]
      have hne := hn.ne'
      have hh : Tendsto (fun τ : ℍ => Complex.exp (π*I*((n:ℂ)^2+n)*(τ:ℂ))) atImInfty
          (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hI : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
        have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
        have hneg : -π*((n:ℝ)^2+n) < 0 :=
          mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by positivity)
        have hE (τ : ℍ) :
            ‖Complex.exp (π*I*((n:ℂ)^2+n)*(τ:ℂ))‖ =
              Real.exp ((-π*((n:ℝ)^2+n))*τ.im) := by
          rw [show (n:ℂ)^2+n = (((n:ℝ)^2+n:ℝ):ℂ) by push_cast; rfl,cuspThetaOneExp_norm]
          rfl
        simp_rw [hE]
        exact Real.tendsto_exp_atBot.comp (hI.const_mul_atTop_of_neg hneg)
      simpa only [ite_eq_right hne,mul_zero,cuspThetaOneTerm] using
        hh.const_mul (((2*(2*(n:ℝ)+1):ℝ):ℂ)*(-1:ℂ)^n)
    · have hY : {τ : ℍ | 1 ≤ τ.im} ∈ atImInfty :=
        (atImInfty_mem _).mpr ⟨1,fun _ => id⟩
      filter_upwards [hY] with τ hτ n
      exact cuspThetaOneTerm_le_bound zero_lt_one n τ hτ
  rw [(hasSum_ite_eq (0:ℕ) (2:ℂ)).tsum_eq] at h
  exact h.congr fun τ => (cuspThetaOneNormalized_series τ.2).symm

end
end PersymmetricExtremals.Chains.SineContinuum
