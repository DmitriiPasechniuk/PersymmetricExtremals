import PersymmetricExtremals.Chains.SineContinuum.AxisNome

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter
open scoped Topology

private theorem axis_q_quadratic_relations {u : ℝ} (hu : 0 < u) :
    π^2 * (axisATwo u - axisAOne u) = axisAOne u * (axisEll u^2 - π^2) ∧
    4 * π^2 * axisR u = axisAOne u^2 * (axisEll u^2 - π^2) := by
  have h := (axisNome_period_relations hu).2.2.2.1
  have hr := (axisR_nome_forms hu).2.1
  constructor
  · rw [h]
    field_simp [pi_ne_zero]
  · calc
      4 * π^2 * axisR u = (4 * axisR u) * π^2 := by ring
      _ = _ := (eq_div_iff (pow_ne_zero 2 pi_ne_zero)).mp hr

private theorem axisAOne_smooth : AxisDifferentiable₃ axisAOne :=
  axisSquare_differentiable₃ axisPsiOne_secondOrder

private theorem axisATwo_smooth : AxisDifferentiable₃ axisATwo :=
  axisSquare_differentiable₃ axisPsiTwo_secondOrder

/-- The two differentiated identities (B.4) on the positive axis. -/
theorem axis_q_first_derivatives {u : ℝ} (hu : 0 < u) :
    π^2 * (deriv axisATwo u - deriv axisAOne u) =
      deriv axisAOne u * (axisEll u^2 - π^2) - 4 * axisEll u ∧
    2 * π^2 * deriv axisR u =
      axisAOne u * (deriv axisAOne u * (axisEll u^2 - π^2) - 2 * axisEll u) := by
  let a := axisAOne
  let b := axisATwo
  let ell := axisEll
  have ha := (axisAOne_smooth u hu).1.hasDerivAt
  have hb := (axisATwo_smooth u hu).1.hasDerivAt
  have hr : DifferentiableAt ℝ axisR u := by
    unfold axisR
    exact ((ha.differentiableAt.mul hb.differentiableAt).sub
      (ha.differentiableAt.pow 2)).div_const 4
  have e : ∀ᶠ x in 𝓝 u, 0 < x := Ioi_mem_nhds hu
  have hEll := ((axisEll_hasDerivAt hu).pow 2).sub_const (π^2)
  have hE₁ : (fun x => π^2 * (b x - a x)) =ᶠ[𝓝 u]
      (fun x => a x * (ell x^2 - π^2)) := e.mono fun _ hx => (axis_q_quadratic_relations hx).1
  have hE₂ : (fun x => 4 * π^2 * axisR x) =ᶠ[𝓝 u]
      (fun x => a x^2 * (ell x^2 - π^2)) := e.mono fun _ hx => (axis_q_quadratic_relations hx).2
  have hd₁ := ((hb.sub ha).const_mul (π^2)).deriv.symm.trans
    ((ha.mul hEll).congr_of_eventuallyEq hE₁).deriv
  have hd₂ := (hr.hasDerivAt.const_mul (4 * π^2)).deriv.symm.trans
    (((ha.pow 2).mul hEll).congr_of_eventuallyEq hE₂).deriv
  have hap := (axisA_pos hu).1.ne'
  norm_num [Pi.pow_apply] at hd₁ hd₂
  field_simp [hap] at hd₁ hd₂
  constructor
  · linear_combination hd₁
  · linear_combination hd₂ / 2

theorem axis_q_U_formula {u : ℝ} (hu : 0 < u) :
    π^2 * axisU u =
      deriv axisAOne u^2 * (axisEll u^2 - π^2) - 4 * axisEll u * deriv axisAOne u := by
  unfold axisU
  linear_combination deriv axisAOne u * (axis_q_first_derivatives hu).1

/-- The differentiated auxiliary product (B.5). -/
theorem axis_q_U_derivative {u : ℝ} (hu : 0 < u) :
    π^2 * axisAOne u * deriv axisU u =
      2 * axisAOne u * deriv axisAOne u * deriv (deriv axisAOne) u * (axisEll u^2 - π^2) -
        4 * axisEll u * (deriv axisAOne u^2 + axisAOne u * deriv (deriv axisAOne) u) +
        8 * deriv axisAOne u := by
  have hda := (axisAOne_smooth u hu).2.1.hasDerivAt
  have hdb := (axisATwo_smooth u hu).2.1.hasDerivAt
  have hdU : DifferentiableAt ℝ axisU u := by
    unfold axisU
    exact hda.differentiableAt.mul (hdb.differentiableAt.sub hda.differentiableAt)
  have hEll := axisEll_hasDerivAt hu
  have hR := ((hda.pow 2).mul ((hEll.pow 2).sub_const (π^2))).sub
    ((hEll.mul hda).const_mul 4)
  have hE : (fun x => π^2 * axisU x) =ᶠ[𝓝 u]
      (fun x => deriv axisAOne x^2 * (axisEll x^2 - π^2) -
        4 * (axisEll x * deriv axisAOne x)) :=
    (show ∀ᶠ x in 𝓝 u, 0 < x from Ioi_mem_nhds hu).mono fun x hx => by
    change π^2 * axisU x = _
    rw [axis_q_U_formula hx]
    ring
  have hd := (hdU.hasDerivAt.const_mul (π^2)).deriv.symm.trans
    (hR.congr_of_eventuallyEq hE).deriv
  norm_num [Pi.pow_apply] at hd
  field_simp [(axisA_pos hu).1.ne'] at hd
  linear_combination hd

theorem axisA_nome_first_integrals {u : ℝ} (hu : 0 < u) :
    2 * axisAOne u * deriv (deriv axisAOne) u =
      deriv axisAOne u^2 - thetaFourNome (axisNome u)^8 ∧
    2 * axisATwo u * deriv (deriv axisATwo) u =
      deriv axisATwo u^2 - thetaTwoNome (axisComplementNome u)^8 := by
  obtain ⟨h₁, h₂⟩ := axisA_firstIntegrals hu
  obtain ⟨_, _, hq, _, _, _, hr, _⟩ := axis_nome_modes hu
  constructor
  · rw [h₁, ← div_pow, hq]
    ring
  · rw [h₂, ← div_pow, hr]
    ring

theorem axisXiOne_q_algebra {u : ℝ} (hu : 0 < u) :
    let a := axisAOne u
    let ap := deriv axisAOne u
    let app := deriv (deriv axisAOne) u
    let ell := axisEll u
    let q := axisNome u
    let h := thetaFourNome q ^ 8;
    -4 * π^2 * a * axisXiOne u =
      3 * π^2 * a * deriv axisU u +
        (ell^2 - π^2) * (thetaThreeNome q^4 + thetaTwoNome q^4) * h -
        8 * π^2 * a * deriv axisR u ∧
    -8 * π^2 * a * deriv axisR u =
      -(ell^2 - π^2) * 4 * a^2 * ap + 8 * ell * a^2 ∧
    6 * a * ap * app = 3 * ap * (ap^2 - h) ∧
    12 * (ap^2 + a * app) = 6 * (3 * ap^2 - h) := by
  have ha := (axis_q_quadratic_relations hu).2
  obtain ⟨_, _, hq₄, hq₃, _, _, _, _⟩ := axis_nome_modes hu
  have hs := (sinh_pos_iff.mpr hu).ne'
  have ht : 4 * π^2 * axisAOne u * (cosh u / sinh u ^ 3 * axisR u) =
      (axisEll u^2 - π^2) * (thetaThreeNome (axisNome u)^4 +
        thetaTwoNome (axisNome u)^4) * thetaFourNome (axisNome u)^8 := by
    calc
      _ = (4 * π^2 * axisR u) *
          (axisAOne u * cosh u / sinh u) / sinh u ^ 2 := by
        field_simp [hs]
      _ = (axisEll u^2 - π^2) *
          (axisAOne u * cosh u / sinh u) * (axisAOne u / sinh u) ^ 2 := by
        rw [ha]
        ring
      _ = _ := by rw [hq₃, hq₄, ← pow_mul]
  have hfi := (axisA_nome_first_integrals hu).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [axisXiOne, axisXiZero_formula hu]
    linear_combination ht
  · linear_combination -4 * axisAOne u * (axis_q_first_derivatives hu).2
  · linear_combination 3 * deriv axisAOne u * hfi
  · linear_combination 6 * hfi

/-- The exact q-side kernel identity (B.6). -/
theorem axisXiOne_nome_formula {u : ℝ} (hu : 0 < u) :
    let a := axisAOne u
    let ap := deriv axisAOne u
    let ell := axisEll u
    let q := axisNome u
    let h := thetaFourNome q ^ 8;
    -4 * π^2 * a * axisXiOne u =
      (ell^2 - π^2) * ((thetaThreeNome q^4 + thetaTwoNome q^4) * h +
        3 * ap * (ap^2 - h) - 4 * a^2 * ap) -
        ell * (6 * (3 * ap^2 - h) - 8 * a^2) + 24 * ap := by
  have hfi := (axisA_nome_first_integrals hu).1
  linear_combination (axisXiOne_q_algebra hu).1 + 3 * axis_q_U_derivative hu -
    4 * axisAOne u * (axis_q_first_derivatives hu).2 +
    (3 * deriv axisAOne u * (axisEll u^2 - π^2) - 6 * axisEll u) * hfi

end
end PersymmetricExtremals.Chains.SineContinuum
