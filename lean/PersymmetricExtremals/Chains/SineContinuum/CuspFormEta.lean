import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

/-- The weight-six form of §1.3, with the argument of eta doubled. -/
def cuspG (z : ℂ) : ℂ := ModularForm.eta (2 * z) ^ 12

/-- The analytic product whose Taylor coefficients give the odd Fourier coefficients of `cuspG`. -/
def cuspEtaProduct (q : ℂ) : ℂ := (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 12

/-- The nome at level one. -/
def cuspNome (z : ℂ) : ℂ := Complex.exp (2 * π * I * z)

/-- The Fourier coefficient at exponent `n`, with the even coefficients zero. -/
def cuspCoefficient (n : ℕ) : ℂ :=
  if n % 2 = 1 then ((n / 2).factorial : ℂ)⁻¹ * iteratedDeriv (n / 2) cuspEtaProduct 0 else 0

/-- The nontrivial character modulo four, as a complex-valued function on exponents. -/
def cuspCharacter (n : ℕ) : ℂ := (ZMod.χ₄ (n : ZMod 4) : ℤ)

/-- The Fourier series of the character twist, indexed by the odd exponents `2 k + 1`. -/
def cuspTwist (z : ℂ) : ℂ :=
  ∑' k : ℕ, cuspCharacter (2 * k + 1) * cuspCoefficient (2 * k + 1) *
    (cuspNome z) ^ (2 * k + 1)

theorem cuspCoefficient_odd (k : ℕ) :
    cuspCoefficient (2 * k + 1) = (k.factorial : ℂ)⁻¹ * iteratedDeriv k cuspEtaProduct 0 := by
  simp [cuspCoefficient, show (2 * k + 1) % 2 = 1 by omega,
    show (2 * k + 1) / 2 = k by omega]

theorem cuspCoefficient_even (k : ℕ) : cuspCoefficient (2 * k) = 0 := by
  simp only [cuspCoefficient, show (2 * k) % 2 ≠ 1 by omega, ite_false]

theorem cuspCharacter_odd (k : ℕ) : cuspCharacter (2 * k + 1) = (-1 : ℂ) ^ k := by
  unfold cuspCharacter
  have h := ZMod.χ₄_eq_neg_one_pow (n := 2 * k + 1) (by omega)
  rw [show (2 * k + 1) / 2 = k by omega] at h
  rw [h, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem cuspNome_norm_lt_one {z : ℂ} (hz : 0 < z.im) : ‖cuspNome z‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩

theorem cuspG_eq_nome (z : ℂ) :
    cuspG z = cuspNome z * cuspEtaProduct (cuspNome z ^ 2) := by
  have hp : (Function.Periodic.qParam 24 (2 * z)) ^ 12 = cuspNome z := by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, cuspNome]
    congr 1
    push_cast
    ring
  have hq : Function.Periodic.qParam 1 (2 * z) = cuspNome z ^ 2 := by
    rw [Function.Periodic.qParam, cuspNome, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [cuspG, ModularForm.eta, mul_pow, hp, cuspEtaProduct]
  simp only [ModularForm.eta_q, hq]

theorem cuspG_hasSum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℕ => cuspCoefficient (2 * k + 1) * cuspNome z ^ (2 * k + 1)) (cuspG z) := by
  have hq : cuspNome z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_iff_norm, sub_zero, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (cuspNome_norm_lt_one hz) (by decide)
  have hprod : DifferentiableOn ℂ cuspEtaProduct (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.fun_pow 12
  rw [cuspG_eq_nome]
  convert (Complex.hasSum_taylorSeries_on_ball hprod hq).mul_left (cuspNome z) using 1
  ext k
  rw [cuspCoefficient_odd, sub_zero, smul_eq_mul, smul_eq_mul, pow_add, pow_mul, pow_one]
  ring

theorem cuspNome_add_half (z : ℂ) : cuspNome (z + 1 / 2) = -cuspNome z := by
  unfold cuspNome
  rw [show 2 * (π : ℂ) * I * (z + 1 / 2) = 2 * π * I * z + π * I by ring,
    exp_add, exp_pi_mul_I, mul_neg_one]

theorem cuspNome_add_quarter (z : ℂ) : cuspNome (z + 1 / 4) = I * cuspNome z := by
  unfold cuspNome
  rw [show 2 * (π : ℂ) * I * (z + 1 / 4) = 2 * π * I * z + π / 2 * I by ring,
    exp_add, exp_pi_div_two_mul_I, mul_comm]

theorem cuspG_add_half (z : ℂ) : cuspG (z + 1 / 2) = -cuspG z := by
  rw [cuspG_eq_nome, cuspG_eq_nome, cuspNome_add_half, neg_sq, neg_mul]

private theorem I_pow_odd (k : ℕ) : I ^ (2 * k + 1) = (-1 : ℂ) ^ k * I := by
  rw [pow_add, pow_mul, I_sq, pow_one]

theorem cuspTwist_hasSum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℕ => cuspCharacter (2 * k + 1) * cuspCoefficient (2 * k + 1) *
      cuspNome z ^ (2 * k + 1)) (-I * cuspG (z + 1 / 4)) := by
  have hshift : 0 < (z + (1 / 4 : ℂ)).im := by
    simpa [add_im, Complex.div_im, Complex.normSq] using hz
  convert (cuspG_hasSum hshift).mul_left (-I) using 1
  ext k
  rw [cuspCharacter_odd, cuspNome_add_quarter, mul_pow, I_pow_odd]
  calc
    _ = -(I ^ 2) * ((-1 : ℂ) ^ k * cuspCoefficient (2 * k + 1) *
        cuspNome z ^ (2 * k + 1)) := by rw [I_sq]; ring
    _ = _ := by ring

theorem cuspTwist_eq_shift {z : ℂ} (hz : 0 < z.im) :
    cuspTwist z = -I * cuspG (z + 1 / 4) :=
  (cuspTwist_hasSum hz).tsum_eq

theorem cuspG_add_quarter {z : ℂ} (hz : 0 < z.im) : cuspG (z + 1 / 4) = I * cuspTwist z := by
  rw [cuspTwist_eq_shift hz, ← mul_assoc, mul_neg, ← pow_two, I_sq, neg_neg, one_mul]

theorem cuspG_sub_quarter {z : ℂ} (hz : 0 < z.im) : cuspG (z - 1 / 4) = -I * cuspTwist z := by
  have h := cuspG_add_half (z - 1 / 4)
  rw [show z - 1 / 4 + 1 / 2 = z + 1 / 4 by ring, cuspG_add_quarter hz] at h
  linear_combination h

end
end PersymmetricExtremals.Chains.SineContinuum
