import PersymmetricExtremals.Chains.SineContinuum.AxisNomeRegularity

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real Set Filter
open scoped Topology

theorem axis_rho_U_formula {u : ℝ} (hu : 0 < u) :
    let s := axisPeriod u
    let ap := deriv axisATwo u
    axisU u = ap^2 * s^2 * (1 - s^2) + (4/π) * ap * (s - 2*s^3) - 16*s^2/π^2 := by
  unfold axisU
  rw [axisAOne_complement_derivative hu]
  field_simp [pi_ne_zero]
  ring

theorem axis_rho_U_derivative {u : ℝ} (hu : 0 < u) :
    let s := axisPeriod u
    let a := axisATwo u
    let ap := deriv axisATwo u
    let app := deriv (deriv axisATwo) u
    a * deriv axisU u = -64*s/π^3 + (8/π^2)*ap*(1-6*s^2) + (2/π)*ap^2*(2*s-4*s^3) +
      2*a*ap*app*s^2*(1-s^2) + (4/π)*a*app*(s-2*s^3) := by
  have hs := axisPeriod_hasDerivAt hu
  have hda : HasDerivAt (deriv axisATwo) (deriv (deriv axisATwo) u) u :=
    ((axisSquare_differentiable₃ axisPsiTwo_secondOrder) u hu).2.1.hasDerivAt
  have h₁ := ((hda.pow 2).mul (hs.pow 2)).mul ((hs.pow 2).const_sub 1)
  have h₂ := ((hda.mul (hs.sub ((hs.pow 3).const_mul 2))).const_mul (4/π))
  have h₃ := ((hs.pow 2).const_mul 16).div_const (π^2)
  have e : axisU =ᶠ[𝓝 u] fun t =>
      deriv axisATwo t^2 * axisPeriod t^2 * (1 - axisPeriod t^2) +
        (4/π) * (deriv axisATwo t * (axisPeriod t - 2*axisPeriod t^3)) -
        16*axisPeriod t^2/π^2 :=
    (show ∀ᶠ t in 𝓝 u, 0 < t from Ioi_mem_nhds hu).mono fun t ht => by
      rw [axis_rho_U_formula ht]
      ring
  have h := (((h₁.add h₂).sub h₃).congr_of_eventuallyEq e).deriv
  norm_num [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply] at h
  rw [h]
  field_simp [pi_ne_zero, (axisA_pos hu).2.ne']
  ring

/-- The five complementary-nome terms of the differentiated auxiliary product. -/
def nomeComplementBracket (r s : ℝ) : ℝ :=
  32 * nomePi r^3 * s / π^3 - 4 / π^2 * nomePi r^2 * nomePiOne r * (1 - 6*s^2) -
    nomePi r * nomePiOne r^2 / π * (2*s - 4*s^3) -
    2 * nomePiOne r * nomePiTwo r * s^2 * (1-s^2) -
    4 / π * nomePi r * nomePiTwo r * (s-2*s^3)

theorem axis_rho_U_bracket {u : ℝ} (hu : 0 < u) :
    -(1/2 : ℝ) * nomePi (axisComplementNome u)^3 * (axisATwo u * deriv axisU u) =
      nomeComplementBracket (axisComplementNome u) (axisPeriod u) := by
  obtain ⟨_, _, _, _, _, hA, _, _⟩ := axis_nome_modes hu
  obtain ⟨hp, hpp⟩ := axisATwo_nome_derivative hu
  rw [axis_rho_U_derivative hu]
  rw [hA, hp, hpp]
  unfold nomeComplementBracket
  field_simp [pi_ne_zero, (nomePi_pos hu).ne']
  ring

theorem axis_rho_kernel_geometry {u : ℝ} (hu : 0 < u) :
    let q := axisComplementNome u
    let s := axisPeriod u
    nomePi q^3 * axisATwo u * axisR u * cosh u / sinh u^3 =
      (1/4) * nomePi q^3 * (thetaThreeNome q^4 + thetaFourNome q^4) *
        thetaTwoNome q^8 * s^2 * (1-s^2) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, h₂, hc⟩ := axis_nome_modes hu
  have hr := (axisR_nome_forms hu).2.2
  have hrs : axisR u = axisATwo u^2 * axisPeriod u^2 * (1 - axisPeriod u^2) / 4 := by
    linear_combination hr / 4
  calc
    _ = nomePi (axisComplementNome u)^3 * axisR u * (axisATwo u * cosh u / sinh u) /
        sinh u^2 := by
      field_simp [(sinh_pos_iff.mpr hu).ne']
    _ = (1/4) * nomePi (axisComplementNome u)^3 * (axisATwo u * cosh u / sinh u) *
        (axisATwo u / sinh u)^2 * axisPeriod u^2 * (1-axisPeriod u^2) := by
      rw [hrs, div_pow]
      ring
    _ = _ := by rw [h₂, hc, ← pow_mul]

/-- The complementary-nome kernel identity (B.7). -/
theorem axisXiZero_nome_formula {u : ℝ} (hu : 0 < u) :
    let q := axisComplementNome u
    let s := axisPeriod u
    nomePi q^3 * axisATwo u * axisXiZero u =
      (3/2) * nomeComplementBracket q s -
      (1/4) * nomePi q^3 * (thetaThreeNome q^4 + thetaFourNome q^4) *
        thetaTwoNome q^8 * s^2 * (1-s^2) := by
  dsimp only
  rw [axisXiZero_formula hu]
  linear_combination (3/2 : ℝ) * axis_rho_U_bracket hu - axis_rho_kernel_geometry hu

end
end PersymmetricExtremals.Chains.SineContinuum
