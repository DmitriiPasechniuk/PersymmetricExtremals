import Mathlib.NumberTheory.ModularForms.Discriminant
import PersymmetricExtremals.Chains.SineContinuum.CuspFormEta

namespace PersymmetricExtremals.Chains.SineContinuum

open UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm

noncomputable section

/-- The sign `(-1)^(ab+cd+bc)` of `γ = [[a, b], [c, d]]` in `SL(2, ℤ)`. -/
def etaTwelveSign (γ : SL(2, ℤ)) : ℂ :=
  (-1 : ℂ) ^ (γ 0 0 * γ 0 1 + γ 1 0 * γ 1 1 + γ 0 1 * γ 1 0).natAbs

private theorem neg_one_pow_natAbs (n : ℤ) :
    (-1 : ℂ) ^ n.natAbs = if 2 ∣ n then 1 else -1 := by
  split_ifs with h
  · exact (Int.natAbs_even.mpr (even_iff_two_dvd.mpr h)).neg_one_pow
  · refine (Int.natAbs_odd.mpr ?_).neg_one_pow
    exact Int.not_even_iff_odd.mp fun he => h (even_iff_two_dvd.mp he)

private theorem neg_one_pow_natAbs_of_dvd {x y z : ℤ} (h : 2 ∣ z - x - y) :
    (-1 : ℂ) ^ z.natAbs = (-1 : ℂ) ^ x.natAbs * (-1 : ℂ) ^ y.natAbs := by
  rw [neg_one_pow_natAbs, neg_one_pow_natAbs, neg_one_pow_natAbs]
  split_ifs <;> first | omega | norm_num

private theorem sign_cocycle_mod_two : ∀ a b c d a' b' c' d' : ZMod 2,
    a * d - b * c = 1 → a' * d' - b' * c' = 1 →
      ((a * a' + b * c') * (a * b' + b * d') + (c * a' + d * c') * (c * b' + d * d') +
        (a * b' + b * d') * (c * a' + d * c')) - (a * b + c * d + b * c) -
        (a' * b' + c' * d' + b' * c') = 0 := by
  decide

/-- The sign `etaTwelveSign` is multiplicative on `SL(2, ℤ)`. -/
theorem etaTwelveSign_mul (γ δ : SL(2, ℤ)) :
    etaTwelveSign (γ * δ) = etaTwelveSign γ * etaTwelveSign δ := by
  unfold etaTwelveSign
  apply neg_one_pow_natAbs_of_dvd
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
  push_cast
  have hγ := congrArg (fun x : ℤ => (x : ZMod 2)) γ.det_coe
  have hδ := congrArg (fun x : ℤ => (x : ZMod 2)) δ.det_coe
  simp only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_one] at hγ hδ
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul]
  exact sign_cocycle_mod_two _ _ _ _ _ _ _ _ hγ hδ

/-- The identity has sign `1`. -/
theorem etaTwelveSign_one : etaTwelveSign 1 = 1 := by
  simp [etaTwelveSign]

/-- The sign squares to `1`. -/
theorem etaTwelveSign_sq (γ : SL(2, ℤ)) : etaTwelveSign γ * etaTwelveSign γ = 1 := by
  rw [etaTwelveSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- An element and its inverse have the same sign. -/
theorem etaTwelveSign_inv (γ : SL(2, ℤ)) : etaTwelveSign γ⁻¹ = etaTwelveSign γ := by
  have h := etaTwelveSign_mul γ γ⁻¹
  rw [mul_inv_cancel, etaTwelveSign_one] at h
  have h2 := etaTwelveSign_sq γ
  calc etaTwelveSign γ⁻¹ = (etaTwelveSign γ * etaTwelveSign γ) * etaTwelveSign γ⁻¹ := by
        rw [h2, one_mul]
    _ = etaTwelveSign γ * (etaTwelveSign γ * etaTwelveSign γ⁻¹) := by ring
    _ = etaTwelveSign γ := by rw [← h, mul_one]

/-- The twelfth power of the Dedekind eta function on the upper half-plane. -/
def etaTwelve (τ : ℍ) : ℂ := ModularForm.eta (τ : ℂ) ^ 12

private theorem csqrt_pow_twelve {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 12 = z ^ 6 := by
  rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul,
    show ((12 : ℕ) : ℂ) * (Complex.log z / 2) = (6 : ℕ) * Complex.log z by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_log hz]

/-- The function `η¹²` changes sign under `τ ↦ -1/τ` in weight six. -/
theorem etaTwelve_slash_S : etaTwelve ∣[(6 : ℤ)] ModularGroup.S = -etaTwelve := by
  ext τ
  rw [SL_slash_apply, modular_S_smul, ModularGroup.denom_S]
  have he : ModularForm.eta (-(τ : ℂ))⁻¹ =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv τ.2
  have hI : Complex.sqrt Complex.I ^ 12 = -1 := by
    rw [csqrt_pow_twelve Complex.I_ne_zero, show (6 : ℕ) = 2 * 3 by rfl, pow_mul,
      Complex.I_sq]
    norm_num
  change ModularForm.eta (-(τ : ℂ))⁻¹ ^ 12 * (τ : ℂ) ^ (-(6 : ℤ)) =
    -(ModularForm.eta (τ : ℂ) ^ 12)
  rw [he, mul_pow, mul_pow, inv_pow, hI, csqrt_pow_twelve τ.ne_zero, zpow_neg, zpow_ofNat]
  field_simp [τ.ne_zero]

/-- The function `η¹²` changes sign under `τ ↦ τ + 1`. -/
theorem etaTwelve_slash_T : etaTwelve ∣[(6 : ℤ)] ModularGroup.T = -etaTwelve := by
  ext τ
  rw [SL_slash_apply, modular_T_smul]
  have hd : denom ModularGroup.T τ = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.T]
  have hg := cuspG_add_half ((τ : ℂ) / 2)
  rw [cuspG, cuspG, show 2 * ((τ : ℂ) / 2 + 1 / 2) = 1 + τ by ring,
    show 2 * ((τ : ℂ) / 2) = τ by ring] at hg
  rw [hd, one_zpow, mul_one]
  change ModularForm.eta (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ 12 = -(ModularForm.eta (τ : ℂ) ^ 12)
  rw [coe_vadd]
  push_cast
  exact hg

/-- The subgroup of `SL(2, ℤ)` acting on `η¹²` in weight six by the sign `etaTwelveSign`. -/
def etaTwelveSignSubgroup : Subgroup SL(2, ℤ) where
  carrier := {γ | etaTwelve ∣[(6 : ℤ)] γ = etaTwelveSign γ • etaTwelve}
  one_mem' := by
    change etaTwelve ∣[(6 : ℤ)] (1 : SL(2, ℤ)) = etaTwelveSign 1 • etaTwelve
    rw [SlashAction.slash_one, etaTwelveSign_one, one_smul]
  mul_mem' := by
    intro γ δ hγ hδ
    change etaTwelve ∣[(6 : ℤ)] γ = etaTwelveSign γ • etaTwelve at hγ
    change etaTwelve ∣[(6 : ℤ)] δ = etaTwelveSign δ • etaTwelve at hδ
    change etaTwelve ∣[(6 : ℤ)] (γ * δ) = etaTwelveSign (γ * δ) • etaTwelve
    rw [SlashAction.slash_mul, hγ, SL_smul_slash, hδ, smul_smul, etaTwelveSign_mul]
  inv_mem' := by
    intro γ hγ
    change etaTwelve ∣[(6 : ℤ)] γ = etaTwelveSign γ • etaTwelve at hγ
    change etaTwelve ∣[(6 : ℤ)] γ⁻¹ = etaTwelveSign γ⁻¹ • etaTwelve
    have h : etaTwelve = etaTwelveSign γ • etaTwelve ∣[(6 : ℤ)] γ⁻¹ := by
      calc etaTwelve = etaTwelve ∣[(6 : ℤ)] (γ * γ⁻¹) := by
            rw [mul_inv_cancel, SlashAction.slash_one]
        _ = (etaTwelve ∣[(6 : ℤ)] γ) ∣[(6 : ℤ)] γ⁻¹ := SlashAction.slash_mul _ _ _ _
        _ = _ := by rw [hγ, SL_smul_slash]
    rw [etaTwelveSign_inv]
    conv_rhs => rw [h]
    rw [smul_smul, etaTwelveSign_sq, one_smul]

/-- Every element of `SL(2, ℤ)` acts on `η¹²` by its sign. -/
theorem etaTwelveSignSubgroup_eq_top : etaTwelveSignSubgroup = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · change etaTwelve ∣[(6 : ℤ)] ModularGroup.S = etaTwelveSign ModularGroup.S • etaTwelve
    rw [etaTwelve_slash_S]
    simp [etaTwelveSign, ModularGroup.S]
  · change etaTwelve ∣[(6 : ℤ)] ModularGroup.T = etaTwelveSign ModularGroup.T • etaTwelve
    rw [etaTwelve_slash_T]
    simp [etaTwelveSign, ModularGroup.T]

/-- The weight-six action of `γ ∈ SL(2, ℤ)` multiplies `η¹²` by `(-1)^(ab+cd+bc)`. -/
theorem etaTwelve_slash (γ : SL(2, ℤ)) :
    (fun τ : ℍ => ModularForm.eta (τ : ℂ) ^ 12) ∣[(6 : ℤ)] γ =
      ((-1 : ℂ) ^ (γ 0 0 * γ 0 1 + γ 1 0 * γ 1 1 + γ 0 1 * γ 1 0).natAbs) •
        (fun τ : ℍ => ModularForm.eta (τ : ℂ) ^ 12) := by
  have h : γ ∈ etaTwelveSignSubgroup := by
    rw [etaTwelveSignSubgroup_eq_top]
    exact Subgroup.mem_top γ
  exact h

/-- The pointwise form of `etaTwelve_slash`: `η(γτ)¹² = ε(γ) (cτ + d)⁶ η(τ)¹²`. -/
theorem etaTwelve_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ((γ • τ : ℍ) : ℂ) ^ 12 =
      etaTwelveSign γ * ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 6 * ModularForm.eta (τ : ℂ) ^ 12 := by
  have h := congrFun (etaTwelve_slash γ) τ
  rw [SL_slash_apply] at h
  have hd : denom γ τ = (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) := ModularGroup.denom_apply γ τ
  rw [hd] at h
  have hne : ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ≠ 0 := hd ▸ denom_ne_zero γ τ
  change ModularForm.eta ((γ • τ : ℍ) : ℂ) ^ 12 * _ ^ (-(6 : ℤ)) =
    etaTwelveSign γ * ModularForm.eta (τ : ℂ) ^ 12 at h
  rw [zpow_neg, zpow_ofNat] at h
  field_simp at h
  rw [h]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
