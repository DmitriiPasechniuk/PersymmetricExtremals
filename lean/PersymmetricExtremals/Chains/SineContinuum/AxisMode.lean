import PersymmetricExtremals.Chains.SineContinuum.Appell
import PersymmetricExtremals.Chains.SineContinuum.AxisCoordinate
import PersymmetricExtremals.Chains.SineContinuum.FrobeniusMatching

namespace PersymmetricExtremals.Chains.SineContinuum

open Filter Set Real
open scoped Topology

noncomputable section

/-- The unscaled complementary solution `F(1-p)`, with its first two derivatives. -/
def complementarySolution : HypergeometricSolution where
  value p := hypergeometricF (1-p)
  firstDerivative p := -regularSolution.firstDerivative (1-p)
  secondDerivative p := regularSolution.secondDerivative (1-p)
  hasDerivAt_value p hp := by
    have h := (regularSolution.hasDerivAt_value (1-p) (reflect_mem hp)).comp p
      ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
    convert h using 1
    · rfl
    · ring
  hasDerivAt_first p hp := by
    have h := ((regularSolution.hasDerivAt_first (1-p) (reflect_mem hp)).comp p
      ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))).neg
    convert h using 1
    · rfl
    · ring
  equation p hp := by
    have h := regularSolution.equation (1-p) (reflect_mem hp)
    change p*(1-p)*regularSolution.secondDerivative (1-p) +
      (1-2*p)*(-regularSolution.firstDerivative (1-p)) - (1/4)*regularSolution.value (1-p) = 0
    linear_combination h

/-- Interpret the hypergeometric equation in terms of ordinary derivatives. -/
theorem hypergeometricSolution_deriv_ode (G : HypergeometricSolution) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    p*(1-p)*deriv (deriv G.value) p + (1-2*p)*deriv G.value p - (1/4)*G.value p = 0 := by
  have E : deriv G.value =ᶠ[𝓝 p] G.firstDerivative :=
    (show ∀ᶠ x in 𝓝 p, x ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds hp).mono
      (fun x hx => (G.hasDerivAt_value x hx).deriv)
  rw [E.deriv_eq, (G.hasDerivAt_value p hp).deriv, (G.hasDerivAt_first p hp).deriv]
  exact G.equation p hp

/-- The substitution that takes a hypergeometric solution to a zero mode. -/
def axisMode (G : HypergeometricSolution) (u : ℝ) : ℝ :=
  axisAmplitude u * G.value (axisLambda u)

theorem axisMode_hasDerivAt (G : HypergeometricSolution) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (axisMode G)
      (deriv axisAmplitude u * G.value (axisLambda u) +
        axisAmplitude u * (G.firstDerivative (axisLambda u) * deriv axisLambda u)) u := by
  rw [(axisAmplitude_hasDerivAt hu).deriv, (axisLambda_hasDerivAt hu).deriv]
  exact (axisAmplitude_hasDerivAt hu).mul
    ((G.hasDerivAt_value _ (axisLambda_mem hu)).comp u (axisLambda_hasDerivAt hu))

private theorem mode_derivative_formula (G : HypergeometricSolution) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (axisMode G))
      (axisAmplitude u / sinh u^2 *
        (4 * axisLambda u^2 * G.secondDerivative (axisLambda u) +
          2 * axisLambda u * (3-cosh u) * G.firstDerivative (axisLambda u) +
          (1-2*cosh u)/4 * G.value (axisLambda u))) u := by
  have hA := axisAmplitude_hasDerivAt hu
  have hL := axisLambda_hasDerivAt hu
  have hG := (G.hasDerivAt_value _ (axisLambda_mem hu)).comp u hL
  have hG' := (G.hasDerivAt_first _ (axisLambda_mem hu)).comp u hL
  have hL' := axisLambda_hasDerivAt_deriv hu
  have h := ((axisAmplitude_hasDerivAt_deriv hu).mul hG).add (hA.mul (hG'.mul hL'))
  have E : deriv (axisMode G) =ᶠ[𝓝 u] fun x =>
      deriv axisAmplitude x * G.value (axisLambda x) +
        axisAmplitude x * (G.firstDerivative (axisLambda x) * deriv axisLambda x) :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono
      (fun _ hx => (axisMode_hasDerivAt G hx).deriv)
  convert h.congr_of_eventuallyEq E using 1
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hA.deriv, hL.deriv]
  field_simp [(sinh_pos_iff.mpr hu).ne']
  ring

/-- The hypergeometric equation becomes the zero-mode equation under the printed substitution. -/
theorem axisMode_hasDerivAt_deriv (G : HypergeometricSolution) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (axisMode G)) (axisPotential u * axisMode G u) u := by
  have hp := axisLambda_mem hu
  have hODE := G.equation _ hp
  have hK :
      4 * axisLambda u^2 * G.secondDerivative (axisLambda u) +
        2 * axisLambda u * (3-cosh u) * G.firstDerivative (axisLambda u) +
        (1-2*cosh u)/4 * G.value (axisLambda u) =
        -(1/4) * G.value (axisLambda u) := by
    rw [(axisLambda_hyperbolic hu).2.2]
    field_simp [(sub_pos.mpr hp.2).ne']
    linear_combination (16*axisLambda u) * hODE
  convert mode_derivative_formula G hu using 1
  rw [hK]
  unfold axisPotential axisMode
  ring

/-- The two zero modes with the normalizations of §6.1. -/
def axisPsiOne : ℝ → ℝ := axisMode regularSolution

def axisPsiTwo : ℝ → ℝ := axisMode complementarySolution

def axisAOne (u : ℝ) : ℝ := axisPsiOne u ^ 2

def axisATwo (u : ℝ) : ℝ := axisPsiTwo u ^ 2

def axisR (u : ℝ) : ℝ := (axisAOne u * axisATwo u - axisAOne u ^ 2) / 4

theorem axisPsiOne_formula (u : ℝ) :
    axisPsiOne u = sqrt 2 * axisLambda u ^ (1/4 : ℝ) * hypergeometricF (axisLambda u) := rfl

theorem axisPsiTwo_formula (u : ℝ) :
    axisPsiTwo u = sqrt 2 * axisLambda u ^ (1/4 : ℝ) * hypergeometricF (1-axisLambda u) := rfl

theorem axisR_formula {u : ℝ} (hu : 0 < u) :
    axisR u = axisLambda u * hypergeometricF (axisLambda u) ^ 2 *
      (hypergeometricF (1-axisLambda u) ^ 2 - hypergeometricF (axisLambda u) ^ 2) := by
  have hs : sqrt (2 : ℝ) ^ 4 = 4 := by
    calc
      _ = (sqrt (2 : ℝ) ^ 2) ^ 2 := by ring
      _ = _ := by norm_num
  have ha : axisAmplitude u ^ 4 = 4 * axisLambda u := by
    unfold axisAmplitude
    rw [mul_pow, hs, ← rpow_mul_natCast (axisLambda_mem hu).1.le (1/4 : ℝ) 4]
    norm_num
  unfold axisR axisAOne axisATwo axisPsiOne axisPsiTwo axisMode
  change ((axisAmplitude u * hypergeometricF (axisLambda u)) ^ 2 *
      (axisAmplitude u * hypergeometricF (1-axisLambda u)) ^ 2 -
      ((axisAmplitude u * hypergeometricF (axisLambda u)) ^ 2) ^ 2) / 4 = _
  calc
    _ = axisAmplitude u ^ 4 / 4 * hypergeometricF (axisLambda u) ^ 2 *
        (hypergeometricF (1-axisLambda u) ^ 2 - hypergeometricF (axisLambda u) ^ 2) := by ring
    _ = _ := by rw [ha]; ring

theorem axisPsiOne_secondOrder : AxisSecondOrderEquation axisPotential axisPsiOne :=
  fun _ hu => ⟨(axisMode_hasDerivAt regularSolution hu).differentiableAt,
    axisMode_hasDerivAt_deriv regularSolution hu⟩

theorem axisPsiTwo_secondOrder : AxisSecondOrderEquation axisPotential axisPsiTwo :=
  fun _ hu => ⟨(axisMode_hasDerivAt complementarySolution hu).differentiableAt,
    axisMode_hasDerivAt_deriv complementarySolution hu⟩

theorem axisSquare_derivations {f : ℝ → ℝ} (hf : AxisSecondOrderEquation axisPotential f)
    {u : ℝ} (hu : 0 < u) :
    let a : ℝ → ℝ := fun x => f x ^ 2
    deriv a u = 2 * f u * deriv f u ∧
      deriv (deriv a) u = 2 * deriv f u ^ 2 - a u / (2 * sinh u ^ 2) := by
  intro a
  have D : AxisDifferentiable₂ f := fun x hx => ⟨(hf x hx).1, (hf x hx).2.differentiableAt⟩
  have H : a = fun x => f x * f x := funext fun x => pow_two (f x)
  rw [H]
  have he := axis_product_first_second D D hu
  refine ⟨he.1.trans (by ring), ?_⟩
  rw [he.2, (hf u hu).2.deriv, axisPotential]
  ring

theorem axisSquare_firstIntegral {f : ℝ → ℝ} (hf : AxisSecondOrderEquation axisPotential f)
    {u : ℝ} (hu : 0 < u) :
    let a : ℝ → ℝ := fun x => f x ^ 2
    2 * a u * deriv (deriv a) u = deriv a u ^ 2 - a u ^ 2 / sinh u ^ 2 := by
  intro a
  rw [(axisSquare_derivations hf hu).1, (axisSquare_derivations hf hu).2]
  dsimp [a]
  ring

theorem axisSquare_thirdOrder {f : ℝ → ℝ} (hf : AxisSecondOrderEquation axisPotential f)
    {u : ℝ} (hu : 0 < u) : axisThirdOrder (fun x => f x ^ 2) u = 0 := by
  have h : AxisSecondOrderEquation (fun x => 0 + axisPotential x) f := by simpa using hf
  have H := axisThirdOrder_ode_product 0 h h hu
  simpa [pow_two] using H

theorem axisSquare_differentiable₃ {f : ℝ → ℝ} (hf : AxisSecondOrderEquation axisPotential f) :
    AxisDifferentiable₃ (fun x => f x ^ 2) := by
  have H := axis_ode_differentiable₃ (fun _ hx => (axisPotential_hasDerivAt hx).differentiableAt) hf
  simpa [pow_two] using axis_product_differentiable₃ H H

/-- The two squared zero modes satisfy the printed first integrals. -/
theorem axisA_firstIntegrals {u : ℝ} (hu : 0 < u) :
    2 * axisAOne u * deriv (deriv axisAOne) u =
      deriv axisAOne u ^ 2 - axisAOne u ^ 2 / sinh u ^ 2 ∧
    2 * axisATwo u * deriv (deriv axisATwo) u =
      deriv axisATwo u ^ 2 - axisATwo u ^ 2 / sinh u ^ 2 :=
  ⟨axisSquare_firstIntegral axisPsiOne_secondOrder hu,
    axisSquare_firstIntegral axisPsiTwo_secondOrder hu⟩

theorem axisA_thirdOrder {u : ℝ} (hu : 0 < u) :
    axisThirdOrder axisAOne u = 0 ∧ axisThirdOrder axisATwo u = 0 :=
  ⟨axisSquare_thirdOrder axisPsiOne_secondOrder hu,
    axisSquare_thirdOrder axisPsiTwo_secondOrder hu⟩

end
end PersymmetricExtremals.Chains.SineContinuum
