import PersymmetricExtremals.Chains.SineContinuum.CuspThetaModularEisenstein
import PersymmetricExtremals.Chains.SineContinuum.CuspHeckeModular

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups Modular

noncomputable section

local notation "𝕢" => Function.Periodic.qParam

private theorem im_add_div_pos {p : ℕ} (hp : 0 < p) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < ((z + 2 * j) / p).im := by
  rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
  simpa using div_pos hz (Nat.cast_pos.mpr hp : (0 : ℝ) < p)

private theorem im_natCast_mul_pos {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) :
    0 < ((p : ℂ) * z).im := by
  simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hp : (0 : ℝ) < p) hz

/-- The first Fourier coefficient of `g` is `1`. -/
theorem cuspCoefficient_one : cuspCoefficient 1 = 1 := by
  have h := cuspCoefficient_odd 0
  simp only [mul_zero, zero_add] at h
  rw [h]
  simp [cuspEtaProduct]

/-- The function `η¹²` does not vanish on the upper half-plane. -/
theorem cuspEtaTwelve_ne_zero {z : ℂ} (hz : 0 < z.im) : cuspEtaTwelve z ≠ 0 :=
  pow_ne_zero 12 (ModularForm.eta_ne_zero hz)

/-- The function `η¹²` is holomorphic on the upper half-plane. -/
theorem cuspEtaTwelve_differentiableAt {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ cuspEtaTwelve z :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 12

/-- The Hecke image is holomorphic on the upper half-plane. -/
theorem cuspHeckeImage_differentiableAt {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (cuspHeckeImage p) z := by
  have h1 : ∀ j ∈ Finset.range p,
      DifferentiableAt ℂ (fun w => cuspEtaTwelve ((w + 2 * j) / p)) z := fun j _ => by
    have h := (cuspEtaTwelve_differentiableAt (im_add_div_pos hp.pos j hz)).comp z
      (show DifferentiableAt ℂ (fun w : ℂ => (w + 2 * j) / p) z by fun_prop)
    exact h
  have h2 : DifferentiableAt ℂ (fun w => cuspEtaTwelve (p * w)) z := by
    have h := (cuspEtaTwelve_differentiableAt (im_natCast_mul_pos hp.pos hz)).comp z
      (show DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) * w) z by fun_prop)
    exact h
  exact ((DifferentiableAt.fun_sum h1).const_mul ((p : ℂ)⁻¹)).add (h2.const_mul ((p : ℂ) ^ 5))

/-- The quotient of the Hecke image by `η¹²`. -/
def cuspHeckeRatio (p : ℕ) (z : ℂ) : ℂ := cuspHeckeImage p z / cuspEtaTwelve z

private theorem hasSum_div_qParam {c : ℕ → ℂ} {q S : ℂ} (hq : q ≠ 0) (h0 : c 0 = 0)
    (h : HasSum (fun n => c n * q ^ n) S) : HasSum (fun n => c (n + 1) • q ^ n) (S / q) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, h0, zero_mul, sub_zero] at h1
  refine (h1.div_const q).congr_fun fun n => ?_
  rw [smul_eq_mul, pow_succ]
  field_simp

/-- The ratio of the Hecke image to `η¹²` tends to `a_p` at `i∞`. -/
theorem cuspHeckeRatio_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun τ : ℍ => cuspHeckeRatio p τ) atImInfty (𝓝 (cuspCoefficient p)) := by
  have hF := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion (h := 2)
    (f := fun τ : ℍ => cuspHeckeImage p τ / 𝕢 2 τ) (by norm_num)
    (fun τ => hasSum_div_qParam (cuspQParamTwo_ne_zero _) (cuspHeckeCoefficient_zero p)
      (cuspHeckeImage_hasSum hp τ.2))
  have hh := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion (h := 2)
    (f := fun τ : ℍ => cuspEtaTwelve τ / 𝕢 2 τ) (by norm_num)
    (fun τ => hasSum_div_qParam (cuspQParamTwo_ne_zero _) cuspCoefficient_zero
      (cuspEtaTwelve_hasSum τ.2))
  simp only [zero_add, cuspHeckeCoefficient_one hp, cuspCoefficient_one] at hF hh
  have h := hF.div hh one_ne_zero
  rw [div_one] at h
  exact h.congr fun τ => div_div_div_cancel_right₀ (cuspQParamTwo_ne_zero _) _ _

/-- The Hecke image of `η¹²` at an odd prime `p` is `a_p η¹²`. -/
theorem cuspHeckeImage_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {z : ℂ} (hz : 0 < z.im) :
    cuspHeckeImage p z = cuspCoefficient p * cuspEtaTwelve z := by
  let f : ModularForm 𝒮ℒ 0 := cuspLevelOneFromST (cuspHeckeRatio p) 0
    (fun w hw => (cuspHeckeImage_differentiableAt hp hw).div
      (cuspEtaTwelve_differentiableAt hw) (cuspEtaTwelve_ne_zero hw))
    (fun w hw => by
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw
      rw [zpow_zero, one_mul, cuspHeckeRatio, cuspHeckeRatio, cuspHeckeImage_S hp hp2 hw,
        cuspEtaTwelve_S hw, neg_div_neg_eq, mul_div_mul_left _ _ (pow_ne_zero 6 hw0)])
    (fun w hw => by
      rw [cuspHeckeRatio, cuspHeckeRatio, cuspHeckeImage_add_one hp hp2 hw,
        cuspEtaTwelve_add_one, neg_div_neg_eq])
    (cuspHeckeRatio_tendsto hp)
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
  have hf (w : ℍ) : cuspHeckeRatio p w = c := congrFun hc w
  have hlim : Tendsto (fun w : ℍ => cuspHeckeRatio p w) atImInfty (𝓝 c) :=
    tendsto_const_nhds.congr fun w => (hf w).symm
  have hcp : c = cuspCoefficient p := tendsto_nhds_unique hlim (cuspHeckeRatio_tendsto hp)
  have h := hf ⟨z, hz⟩
  rw [hcp] at h
  change cuspHeckeImage p z / cuspEtaTwelve z = cuspCoefficient p at h
  rwa [div_eq_iff (cuspEtaTwelve_ne_zero hz)] at h

/-- The Hecke relation `a_{pn} + [p ∣ n] p⁵ a_{n/p} = a_p a_n` at an odd prime `p`. -/
theorem cuspCoefficient_hecke {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    cuspCoefficient (p * n) + (if p ∣ n then (p : ℂ) ^ 5 * cuspCoefficient (n / p) else 0) =
      cuspCoefficient p * cuspCoefficient n := by
  have hd : ∀ τ : ℍ, HasSum (fun m => (cuspHeckeCoefficient p m -
      cuspCoefficient p * cuspCoefficient m) * 𝕢 2 τ ^ m) 0 := by
    intro τ
    have h1 := cuspHeckeImage_hasSum hp τ.2
    have h2 := (cuspEtaTwelve_hasSum τ.2).mul_left (cuspCoefficient p)
    rw [← cuspHeckeImage_eq hp hp2 τ.2] at h2
    have h := h1.sub h2
    rw [sub_self] at h
    exact h.congr_fun fun m => by ring
  exact sub_eq_zero.mp (cuspQParamTwo_coeff_eq_zero hd n)

/-- The recursion `a_{p^{r+2}} = a_p a_{p^{r+1}} - p⁵ a_{p^r}` at an odd prime `p`. -/
theorem cuspCoefficient_prime_pow_succ_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : ℕ) :
    cuspCoefficient (p ^ (r + 2)) =
      cuspCoefficient p * cuspCoefficient (p ^ (r + 1)) - (p : ℂ) ^ 5 * cuspCoefficient (p ^ r) := by
  have h := cuspCoefficient_hecke hp hp2 (p ^ (r + 1))
  have hmul : p * p ^ (r + 1) = p ^ (r + 2) := by ring
  have hdiv : p ^ (r + 1) / p = p ^ r := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero r)), hmul, hdiv] at h
  linear_combination h

private theorem cuspCoefficient_prime_pow_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ}
    (hk : ¬p ∣ k) (r : ℕ) :
    cuspCoefficient (p ^ r * k) = cuspCoefficient (p ^ r) * cuspCoefficient k ∧
      cuspCoefficient (p ^ (r + 1) * k) = cuspCoefficient (p ^ (r + 1)) * cuspCoefficient k := by
  induction r with
  | zero =>
    refine ⟨by simp [cuspCoefficient_one], ?_⟩
    have h := cuspCoefficient_hecke hp hp2 k
    rw [ite_eq_right hk, add_zero] at h
    simpa using h
  | succ r ih =>
    refine ⟨ih.2, ?_⟩
    have h := cuspCoefficient_hecke hp hp2 (p ^ (r + 1) * k)
    have hdvd : p ∣ p ^ (r + 1) * k := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero r)) k
    have hmul : p * (p ^ (r + 1) * k) = p ^ (r + 2) * k := by ring
    have hdiv : p ^ (r + 1) * k / p = p ^ r * k := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [ite_eq_left hdvd, hmul, hdiv, ih.1, ih.2] at h
    rw [show r + 1 + 1 = r + 2 from rfl, cuspCoefficient_prime_pow_succ_succ hp hp2 r]
    linear_combination h

/-- The coefficients of `g` are multiplicative: `a_{mn} = a_m a_n` for coprime `m` and `n`. -/
theorem cuspCoefficient_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    cuspCoefficient (m * n) = cuspCoefficient m * cuspCoefficient n := by
  induction m using Nat.recOnPosPrimePosCoprime generalizing n with
  | prime_pow p k hp hk =>
    by_cases hp2 : p = 2
    · subst hp2
      have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
      rw [cuspCoefficient_of_two_dvd h2, cuspCoefficient_of_two_dvd (dvd_mul_of_dvd_left h2 n),
        zero_mul]
    · have hpn : ¬p ∣ n :=
        (Nat.Prime.coprime_iff_not_dvd hp).mp ((Nat.coprime_pow_left_iff hk p n).mp h)
      exact (cuspCoefficient_prime_pow_mul hp hp2 hpn k).1
  | zero =>
    obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp h
    simp [cuspCoefficient_one]
  | one => simp [cuspCoefficient_one]
  | coprime a b _ _ hab iha ihb =>
    rw [mul_assoc, iha (Nat.Coprime.mul_right hab (Nat.Coprime.coprime_mul_right h)),
      ihb (Nat.Coprime.coprime_mul_left h), iha hab]
    ring

end
end PersymmetricExtremals.Chains.SineContinuum
