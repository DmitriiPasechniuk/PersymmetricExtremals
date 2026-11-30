import PersymmetricExtremals.Chains.SineContinuum.FrobeniusEquation
import Mathlib.Analysis.Calculus.MeanValue

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set
noncomputable section

/-- The value and two derivatives of a solution of the specific hypergeometric equation. -/
structure HypergeometricSolution where
  value : ℝ → ℝ
  firstDerivative : ℝ → ℝ
  secondDerivative : ℝ → ℝ
  hasDerivAt_value : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt value (firstDerivative p) p
  hasDerivAt_first : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt firstDerivative (secondDerivative p) p
  equation : ∀ p ∈ Ioo (0 : ℝ) 1,
    p*(1-p)*secondDerivative p + (1-2*p)*firstDerivative p - (1/4)*value p = 0

private theorem norm_lt_one_of_parameter {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ‖p‖ < 1 := by
  simpa only [Real.norm_eq_abs, abs_of_pos hp.1] using hp.2

def regularSolution : HypergeometricSolution where
  value := hypergeometricF
  firstDerivative := scalarPowerSeries (derivativeCoefficients regularCoefficient)
  secondDerivative := scalarPowerSeries (derivativeCoefficients (derivativeCoefficients regularCoefficient))
  hasDerivAt_value := fun _ hp => F_derivative_series (norm_lt_one_of_parameter hp)
  hasDerivAt_first := fun _ hp => F_second_derivative_series (norm_lt_one_of_parameter hp)
  equation := fun _ hp => F_differential_equation_series (norm_lt_one_of_parameter hp)

def reflectedSolution : HypergeometricSolution where
  value := fun p => π * hypergeometricF (1 - p)
  firstDerivative := fun p => -π * regularSolution.firstDerivative (1 - p)
  secondDerivative := fun p => π * regularSolution.secondDerivative (1 - p)
  hasDerivAt_value := by
    intro p hp
    have hp' := reflect_mem hp
    have hl := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
    have h := ((regularSolution.hasDerivAt_value (1-p) hp').comp p hl).const_mul π
    convert h using 1
    · rfl
    · ring
  hasDerivAt_first := by
    intro p hp
    have hp' := reflect_mem hp
    have hl := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
    have h := ((regularSolution.hasDerivAt_first (1-p) hp').comp p hl).const_mul (-π)
    convert h using 1
    · rfl
    · ring
  equation := by
    intro p hp
    have h := regularSolution.equation (1-p) (reflect_mem hp)
    change p*(1-p)*(π*regularSolution.secondDerivative (1-p)) +
      (1-2*p)*(-π*regularSolution.firstDerivative (1-p)) -
      (1/4)*(π*regularSolution.value (1-p)) = 0
    linear_combination π * h

/-- The candidate `π F(1-p)` obtained by the coefficient recurrence. -/
def logarithmicBranch (p : ℝ) : ℝ :=
  scalarPowerSeries logarithmicCoefficient p - hypergeometricF p * log p

def logarithmicBranchFirst (p : ℝ) : ℝ :=
  scalarPowerSeries (derivativeCoefficients logarithmicCoefficient) p -
    regularSolution.firstDerivative p * log p - hypergeometricF p / p

private def logarithmicBranchSecond (p : ℝ) : ℝ :=
  scalarPowerSeries (derivativeCoefficients (derivativeCoefficients logarithmicCoefficient)) p -
    regularSolution.secondDerivative p * log p - 2 * regularSolution.firstDerivative p / p +
      hypergeometricF p / p^2

def logarithmicSolution : HypergeometricSolution where
  value := logarithmicBranch
  firstDerivative := logarithmicBranchFirst
  secondDerivative := logarithmicBranchSecond
  hasDerivAt_value := by
    intro p hp
    have hlog := Real.hasDerivAt_log hp.1.ne'
    have h := (logarithmic_derivative_series (norm_lt_one_of_parameter hp)).sub
      ((regularSolution.hasDerivAt_value p hp).mul hlog)
    convert h using 1
    · rfl
    · simp only [regularSolution, logarithmicBranchFirst, div_eq_mul_inv]
      ring
  hasDerivAt_first := by
    intro p hp
    have hlog := Real.hasDerivAt_log hp.1.ne'
    have hF := regularSolution.hasDerivAt_value p hp
    have hF' := regularSolution.hasDerivAt_first p hp
    have h := ((logarithmic_second_derivative_series (norm_lt_one_of_parameter hp)).sub
      (hF'.mul hlog)).sub (hF.div (hasDerivAt_id p) hp.1.ne')
    convert h using 1
    · rfl
    · simp only [regularSolution, logarithmicBranchSecond, id_eq, mul_one]
      field_simp [hp.1.ne']
      ring
  equation := by
    intro p hp
    have hn := norm_lt_one_of_parameter hp
    have hF := regularSolution.equation p hp
    have hB := logarithmic_differential_equation_series hn
    have hr := scalarPowerSeries_logarithmic_rhs regularCoefficient p
      (series_summable regular_bound hn)
      (series_summable (derivativeCoefficients_bound regularCoefficient 1 0 zero_le_one regular_bound) hn)
    rw [hr, show scalarPowerSeries regularCoefficient p = hypergeometricF p from
      (hypergeometricF_regular_series p).symm] at hB
    change p*(1-p)*logarithmicBranchSecond p +
      (1-2*p)*logarithmicBranchFirst p - (1/4)*logarithmicBranch p = 0
    simp only [logarithmicBranchSecond, logarithmicBranchFirst, logarithmicBranch]
    have he :
        p*(1-p)*(scalarPowerSeries (derivativeCoefficients (derivativeCoefficients logarithmicCoefficient)) p -
          regularSolution.secondDerivative p * log p - 2 * regularSolution.firstDerivative p / p +
            hypergeometricF p / p^2) +
        (1-2*p)*(scalarPowerSeries (derivativeCoefficients logarithmicCoefficient) p -
          regularSolution.firstDerivative p * log p - hypergeometricF p / p) -
        (1/4)*(scalarPowerSeries logarithmicCoefficient p - hypergeometricF p * log p) =
        (p*(1-p)*scalarPowerSeries (derivativeCoefficients (derivativeCoefficients logarithmicCoefficient)) p +
          (1-2*p)*scalarPowerSeries (derivativeCoefficients logarithmicCoefficient) p -
          (1/4)*scalarPowerSeries logarithmicCoefficient p) -
          log p * (p*(1-p)*regularSolution.secondDerivative p +
            (1-2*p)*regularSolution.firstDerivative p - (1/4)*hypergeometricF p) -
          2*(1-p)*regularSolution.firstDerivative p + hypergeometricF p := by
      field_simp [hp.1.ne']
      ring
    rw [he]
    change p*(1-p)*regularSolution.secondDerivative p +
      (1-2*p)*regularSolution.firstDerivative p - (1/4)*hypergeometricF p = 0 at hF
    change p*(1-p)*scalarPowerSeries (derivativeCoefficients (derivativeCoefficients logarithmicCoefficient)) p +
      (1-2*p)*scalarPowerSeries (derivativeCoefficients logarithmicCoefficient) p -
      (1/4)*scalarPowerSeries logarithmicCoefficient p =
      2*(1-p)*regularSolution.firstDerivative p - hypergeometricF p at hB
    rw [hB, hF]
    ring

def weightedWronskian (F G : HypergeometricSolution) (p : ℝ) : ℝ :=
  p*(1-p)*(F.value p * G.firstDerivative p - G.value p * F.firstDerivative p)

theorem weightedWronskian_constant (F G : HypergeometricSolution) :
    ∃ c : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, weightedWronskian F G p = c := by
  have hder (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (weightedWronskian F G) 0 p := by
    have h₁ := (F.hasDerivAt_value p hp).mul (G.hasDerivAt_first p hp)
    have h₂ := (G.hasDerivAt_value p hp).mul (F.hasDerivAt_first p hp)
    have h₀ := (hasDerivAt_id p).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
    have h := h₀.mul (h₁.sub h₂)
    convert h using 1
    · rfl
    · simp only [Pi.mul_apply, Pi.sub_apply, id_eq, zero_sub, one_mul]
      have hf := F.equation p hp
      have hg := G.equation p hp
      linear_combination G.value p * hf - F.value p * hg
  apply isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
  · exact fun p hp => (hder p hp).differentiableAt.differentiableWithinAt
  · exact fun p hp => (hder p hp).deriv

end
end PersymmetricExtremals.Chains.SineContinuum
