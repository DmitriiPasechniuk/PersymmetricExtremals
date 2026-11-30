import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import PersymmetricExtremals.Chains.SineContinuum.CuspEtaSign

/-!
# `η(2τ)¹²` as a cusp form of weight six on `Γ₀(4)`

The function `cuspG` is `2⁻⁵` times the weight-six slash of `η¹²` by `diag(2, 1)`. Conjugation by
`diag(2, 1)` carries `Γ₀(4)` to elements of `SL(2, ℤ)` with even off-diagonal entries, on which
the sign of `η¹²` is trivial. For every `γ ∈ SL(2, ℤ)`, the product `diag(2, 1) γ` is an element of
`SL(2, ℤ)` times an upper triangular matrix, so the form vanishes at every cusp.
-/

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter ModularForm CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm Topology Manifold

noncomputable section

/-- The function `cuspG` on the upper half-plane. -/
def cuspGUpper (τ : ℍ) : ℂ := cuspG (τ : ℂ)

/-- The matrix `diag(2, 1)`, acting on the upper half-plane by `τ ↦ 2τ`. -/
def cuspDoubling : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp)

theorem cuspDoubling_det : cuspDoubling.det.val = 2 := by
  simp [cuspDoubling, GeneralLinearGroup.val_det_apply, det_fin_two_of]

theorem cuspDoubling_smul (τ : ℍ) : ((cuspDoubling • τ : ℍ) : ℂ) = 2 * τ := by
  rw [coe_smul_of_det_pos (by rw [cuspDoubling_det]; norm_num)]
  simp [num, denom, cuspDoubling]

theorem etaTwelve_slash_doubling (τ : ℍ) :
    (etaTwelve ∣[(6 : ℤ)] cuspDoubling) τ = 32 * cuspGUpper τ := by
  have hσ : σ cuspDoubling = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [σ, ite_eq_left (by rw [cuspDoubling_det]; norm_num)]
  rw [slash_apply, hσ, ContinuousAlgEquiv.refl_apply, cuspDoubling_det, etaTwelve,
    cuspDoubling_smul, cuspGUpper, cuspG]
  simp [denom, cuspDoubling]
  norm_num
  ring

theorem cuspGUpper_eq_smul :
    cuspGUpper = ((32⁻¹ : ℝ) : ℂ) • (etaTwelve ∣[(6 : ℤ)] cuspDoubling) := by
  ext τ
  rw [Pi.smul_apply, etaTwelve_slash_doubling, smul_eq_mul]
  push_cast
  ring

theorem cuspGUpper_slash (g : GL (Fin 2) ℝ) :
    cuspGUpper ∣[(6 : ℤ)] g = ((32⁻¹ : ℝ) : ℂ) • (etaTwelve ∣[(6 : ℤ)] (cuspDoubling * g)) := by
  rw [cuspGUpper_eq_smul, smul_slash, σ_ofReal, SlashAction.slash_mul]

private theorem cuspSL_exists_entries {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), γ 0 0 = a ∧ γ 0 1 = b ∧ γ 1 0 = c ∧ γ 1 1 = d :=
  ⟨⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩, rfl, rfl, rfl, rfl⟩

private theorem cuspSL_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  rw [← det_fin_two]
  exact γ.det_coe

private theorem cuspGL_mul_apply (g h : GL (Fin 2) ℝ) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem cuspGL_ext {g h : GL (Fin 2) ℝ} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1)
    (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem cuspMapGL_apply (γ : SL(2, ℤ)) (i j : Fin 2) : mapGL ℝ γ i j = (γ i j : ℝ) := by
  simp

private theorem cuspDoubling_apply :
    cuspDoubling 0 0 = 2 ∧ cuspDoubling 0 1 = 0 ∧ cuspDoubling 1 0 = 0 ∧ cuspDoubling 1 1 = 1 := by
  simp [cuspDoubling]

/-- Conjugation by `diag(2, 1)` maps `Γ₀(4)` into `SL(2, ℤ)` with trivial sign of `η¹²`. -/
theorem cuspDoubling_conj {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) : ∃ γ' : SL(2, ℤ),
    cuspDoubling * mapGL ℝ γ = mapGL ℝ γ' * cuspDoubling ∧
      (-1 : ℂ) ^ (γ' 0 0 * γ' 0 1 + γ' 1 0 * γ' 1 1 + γ' 0 1 * γ' 1 0).natAbs = 1 := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp hγ)
  push_cast at hm
  obtain ⟨γ', h00, h01, h10, h11⟩ := cuspSL_exists_entries (a := γ 0 0) (b := 2 * γ 0 1)
    (c := 2 * m) (d := γ 1 1) (by linear_combination cuspSL_det γ + (γ 0 1) * hm)
  obtain ⟨d00, d01, d10, d11⟩ := cuspDoubling_apply
  refine ⟨γ', ?_, ?_⟩
  · apply cuspGL_ext <;>
      simp only [cuspGL_mul_apply, cuspMapGL_apply, d00, d01, d10, d11, h00, h01, h10, h11, hm] <;>
      push_cast <;> ring
  · rw [h00, h01, h10, h11, show γ 0 0 * (2 * γ 0 1) + 2 * m * γ 1 1 + 2 * γ 0 1 * (2 * m) =
      2 * (γ 0 0 * γ 0 1 + m * γ 1 1 + 2 * γ 0 1 * m) by ring, Int.natAbs_mul, pow_mul]
    norm_num

/-- For `γ ∈ SL(2, ℤ)`, `diag(2, 1) γ` is an element of `SL(2, ℤ)` times an upper triangular
matrix. -/
theorem cuspDoubling_decomp (γ : SL(2, ℤ)) : ∃ γ' : SL(2, ℤ), ∃ β : GL (Fin 2) ℝ,
    β 1 0 = 0 ∧ cuspDoubling * mapGL ℝ γ = mapGL ℝ γ' * β := by
  have key : ∃ γ' : SL(2, ℤ), γ' 0 0 * γ 1 0 = 2 * γ 0 0 * γ' 1 0 := by
    rcases Int.even_or_odd (γ 1 0) with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨γ', h00, -, h10, -⟩ := cuspSL_exists_entries (a := γ 0 0) (b := 2 * γ 0 1)
        (c := m) (d := γ 1 1) (by linear_combination cuspSL_det γ + (γ 0 1) * hm)
      exact ⟨γ', by rw [h00, h10, hm]; ring⟩
    · obtain ⟨γ', h00, -, h10, -⟩ := cuspSL_exists_entries (a := 2 * γ 0 0)
        (b := γ 0 1 + γ 0 0 * γ 1 1) (c := 2 * m + 1) (d := γ 1 1 * (m + 1))
        (by linear_combination cuspSL_det γ + (γ 0 1) * hm)
      exact ⟨γ', by rw [h00, h10, hm]⟩
  obtain ⟨γ', hγ'⟩ := key
  refine ⟨γ', (mapGL ℝ γ')⁻¹ * (cuspDoubling * mapGL ℝ γ), ?_, (mul_inv_cancel_left _ _).symm⟩
  set β := (mapGL ℝ γ')⁻¹ * (cuspDoubling * mapGL ℝ γ)
  have hM : mapGL ℝ γ' * β = cuspDoubling * mapGL ℝ γ := mul_inv_cancel_left _ _
  obtain ⟨d00, d01, d10, d11⟩ := cuspDoubling_apply
  have h0 := congrArg (fun g : GL (Fin 2) ℝ => g 0 0) hM
  have h1 := congrArg (fun g : GL (Fin 2) ℝ => g 1 0) hM
  simp only [cuspGL_mul_apply, cuspMapGL_apply, d00, d01, d10, d11] at h0 h1
  have hdet : ((γ' 0 0 : ℤ) : ℝ) * γ' 1 1 - (γ' 0 1 : ℝ) * γ' 1 0 = 1 := by
    exact_mod_cast cuspSL_det γ'
  have hk : ((γ' 0 0 : ℤ) : ℝ) * γ 1 0 = 2 * γ 0 0 * γ' 1 0 := by exact_mod_cast hγ'
  linear_combination (γ' 0 0 : ℝ) * h1 - (γ' 1 0 : ℝ) * h0 - β 1 0 * hdet + hk

theorem etaTwelve_isZeroAtImInfty : IsZeroAtImInfty etaTwelve := by
  have hΔ : Tendsto (fun τ : ℍ => ‖ModularForm.discriminant τ‖) atImInfty (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ModularForm.discriminant_isZeroAtImInfty
  have h := (Real.continuous_sqrt.tendsto 0).comp hΔ
  rw [Real.sqrt_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h.congr fun τ => ?_)
  rw [Function.comp_apply, ModularForm.discriminant, etaTwelve,
    show ModularForm.eta (τ : ℂ) ^ 24 = (ModularForm.eta (τ : ℂ) ^ 12) ^ 2 by ring, norm_pow,
    Real.sqrt_sq (norm_nonneg _)]

theorem cuspGUpper_mdifferentiable : MDiff cuspGUpper := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := cuspG) (fun z hz => ?_) fun z hz => ?_
  · have h2 : (2 * z) ∈ upperHalfPlaneSet := by
      change 0 < (2 * z).im
      simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) hz
    exact (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h2).comp z
      ((differentiableAt_id).const_mul 2)).pow 12).differentiableWithinAt
  · simp [cuspGUpper, ofComplex_apply_of_im_pos hz]

theorem cuspGUpper_slash_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) :
    cuspGUpper ∣[(6 : ℤ)] mapGL ℝ γ = cuspGUpper := by
  obtain ⟨γ', hconj, hsign⟩ := cuspDoubling_conj hγ
  have hη : etaTwelve ∣[(6 : ℤ)] mapGL ℝ γ' = etaTwelve := by
    have h := etaTwelve_slash γ'
    rw [hsign, one_smul] at h
    exact h
  have h1 : cuspGUpper ∣[(6 : ℤ)] (1 : GL (Fin 2) ℝ) = cuspGUpper := SlashAction.slash_one _ _
  conv_rhs => rw [← h1]
  rw [cuspGUpper_slash, cuspGUpper_slash, hconj, SlashAction.slash_mul, hη, mul_one]

theorem cuspGUpper_slash_isZeroAtImInfty (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (cuspGUpper ∣[(6 : ℤ)] γ) := by
  obtain ⟨γ', β, hβ, hdec⟩ := cuspDoubling_decomp γ
  have hη : etaTwelve ∣[(6 : ℤ)] mapGL ℝ γ' =
      ((-1 : ℂ) ^ (γ' 0 0 * γ' 0 1 + γ' 1 0 * γ' 1 1 + γ' 0 1 * γ' 1 0).natAbs) • etaTwelve :=
    etaTwelve_slash γ'
  change IsZeroAtImInfty (cuspGUpper ∣[(6 : ℤ)] (mapGL ℝ γ : GL (Fin 2) ℝ))
  rw [cuspGUpper_slash, hdec, SlashAction.slash_mul, hη, smul_slash]
  exact Filter.ZeroAtFilter.smul _
    (Filter.ZeroAtFilter.smul _ (etaTwelve_isZeroAtImInfty.slash 6 hβ))

/-- `g(τ) = η(2τ)¹²` as a cusp form of weight six on `Γ₀(4)`. -/
def cuspFormG : CuspForm (Gamma0 4) 6 where
  toFun := cuspGUpper
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact cuspGUpper_slash_Gamma0 hγ
  holo' := cuspGUpper_mdifferentiable
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    exact cuspGUpper_slash_isZeroAtImInfty γ

theorem cuspFormG_apply (τ : ℍ) : cuspFormG τ = cuspG (τ : ℂ) := rfl

/-- The Fourier series of `cuspG` in the level-one nome, with the even coefficients zero. -/
theorem cuspG_hasSum_qParam (τ : ℍ) :
    HasSum (fun m : ℕ => cuspCoefficient m • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (cuspG (τ : ℂ)) := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) = cuspNome τ := by
    simp [Function.Periodic.qParam, cuspNome]
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    simp only at h
    omega
  rw [hq, ← hinj.hasSum_iff]
  · exact cuspG_hasSum τ.im_pos
  · intro m hm
    have hm2 : m % 2 = 0 := by
      by_contra h
      exact hm ⟨m / 2, show 2 * (m / 2) + 1 = m by omega⟩
    rw [show m = 2 * (m / 2) by omega, cuspCoefficient_even, zero_smul]

/-- The Mathlib `q`-expansion coefficients of `cuspFormG` are the coefficients `cuspCoefficient`. -/
theorem cuspFormG_coeff (n : ℕ) : (qExpansion 1 cuspFormG).coeff n = cuspCoefficient n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos (by simp) cuspG_hasSum_qParam n).symm

end
end PersymmetricExtremals.Chains.SineContinuum
