import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.RootsOfUnity.Complex
import PersymmetricExtremals.Chains.SineContinuum.CuspFormEta

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable section

local notation "𝕢" => Function.Periodic.qParam

/-- The function `η(z)¹² = g(z/2)` on the complex plane. -/
def cuspEtaTwelve (z : ℂ) : ℂ := ModularForm.eta z ^ 12

/-- The Hecke image `(1/p) Σ_{j<p} h((z+2j)/p) + p⁵ h(pz)` of `h = η¹²`. -/
def cuspHeckeImage (p : ℕ) (z : ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, cuspEtaTwelve ((z + 2 * j) / p) +
    (p : ℂ) ^ 5 * cuspEtaTwelve (p * z)

/-- The coefficient `a_{pn} + [p ∣ n] p⁵ a_{n/p}` of the Hecke image. -/
def cuspHeckeCoefficient (p n : ℕ) : ℂ :=
  cuspCoefficient (p * n) + (if p ∣ n then (p : ℂ) ^ 5 * cuspCoefficient (n / p) else 0)

/-- `η(z)¹² = g(z/2)`. -/
theorem cuspEtaTwelve_eq_cuspG (z : ℂ) : cuspEtaTwelve z = cuspG (z / 2) := by
  rw [cuspEtaTwelve, cuspG, mul_div_cancel₀ z two_ne_zero]

/-- The coefficients of `g` vanish at even indices. -/
theorem cuspCoefficient_of_two_dvd {n : ℕ} (hn : 2 ∣ n) : cuspCoefficient n = 0 := by
  obtain ⟨k, rfl⟩ := hn
  exact cuspCoefficient_even k

/-- The constant coefficient of `g` vanishes. -/
theorem cuspCoefficient_zero : cuspCoefficient 0 = 0 :=
  cuspCoefficient_of_two_dvd (dvd_zero 2)

/-- The parameter `𝕢 2 z` is `e^{πiz}`. -/
theorem cuspQParamTwo_eq (z : ℂ) : 𝕢 2 z = Complex.exp (π * I * z) := by
  rw [Function.Periodic.qParam]
  congr 1
  push_cast
  ring

/-- The parameter `𝕢 2 z` does not vanish. -/
theorem cuspQParamTwo_ne_zero (z : ℂ) : 𝕢 2 z ≠ 0 := Complex.exp_ne_zero _

/-- The parameter `𝕢 2` changes sign under `z ↦ z + 1`. -/
theorem cuspQParamTwo_add_one (z : ℂ) : 𝕢 2 (z + 1) = -𝕢 2 z := by
  rw [cuspQParamTwo_eq, cuspQParamTwo_eq, mul_add, mul_one, Complex.exp_add, exp_pi_mul_I, mul_neg_one]

/-- `𝕢 2 (pz) = (𝕢 2 z)^p`. -/
theorem cuspQParamTwo_natCast_mul (p : ℕ) (z : ℂ) : 𝕢 2 (p * z) = 𝕢 2 z ^ p := by
  rw [cuspQParamTwo_eq, cuspQParamTwo_eq, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The Fourier expansion `η(z)¹² = Σ_m a_m e^{πimz}` with all exponents. -/
theorem cuspEtaTwelve_hasSum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℕ => cuspCoefficient m * 𝕢 2 z ^ m) (cuspEtaTwelve z) := by
  have hz2 : 0 < (z / 2).im := by
    rw [Complex.div_ofNat_im]
    positivity
  have hnome : cuspNome (z / 2) = 𝕢 2 z := by
    rw [cuspNome, Function.Periodic.qParam]
    congr 1
    push_cast
    ring
  have h := cuspG_hasSum hz2
  rw [hnome, ← cuspEtaTwelve_eq_cuspG] at h
  refine (Function.Injective.hasSum_iff (g := fun k : ℕ => 2 * k + 1)
    (f := fun m : ℕ => cuspCoefficient m * 𝕢 2 z ^ m)
    (fun a b hab => by simp only at hab; omega) ?_).mp h
  intro m hm
  have h2 : 2 ∣ m := by
    by_contra hc
    exact hm ⟨m / 2, by simp only; omega⟩
  simp only [cuspCoefficient_of_two_dvd h2, zero_mul]

/-- The `p`-th root of unity filter: `Σ_{j<p} e^{πim(z+2j)/p}` is `p e^{πi(m/p)z}` or `0`. -/
theorem cuspQParamTwo_root_sum {p : ℕ} (hp : p.Prime) (m : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.range p, 𝕢 2 ((z + 2 * j) / p) ^ m =
      if p ∣ m then (p : ℂ) * 𝕢 2 z ^ (m / p) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set u := Complex.exp (π * I * z / p) with hu
  set ω := Complex.exp (2 * π * I / p) with hω
  have hterm (j : ℕ) : 𝕢 2 ((z + 2 * j) / p) ^ m = u ^ m * (ω ^ m) ^ j := by
    rw [← pow_mul, mul_comm m j, pow_mul, ← mul_pow, hu, hω, ← Complex.exp_nat_mul _ j,
      ← Complex.exp_add, cuspQParamTwo_eq]
    congr 2
    field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hprim : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  split_ifs with hm
  · obtain ⟨n, rfl⟩ := hm
    have hωp : ω ^ (p * n) = 1 := by rw [pow_mul, hprim.pow_eq_one, one_pow]
    have hup : u ^ p = 𝕢 2 z := by
      rw [hu, ← Complex.exp_nat_mul, cuspQParamTwo_eq]
      congr 1
      field_simp
    rw [hωp, Nat.mul_div_cancel_left n hp.pos, pow_mul, hup]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  · have hcop : m.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
    rw [(hprim.pow_of_coprime m hcop).geom_sum_eq_zero hp.one_lt, mul_zero]

/-- The averaged sum `(1/p) Σ_{j<p} h((z+2j)/p)` has the coefficients `a_{pn}`. -/
theorem cuspEtaTwelve_average_hasSum {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ => cuspCoefficient (p * n) * 𝕢 2 z ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, cuspEtaTwelve ((z + 2 * j) / p)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have him (j : ℕ) : 0 < ((z + 2 * j) / p).im := by
    have : ((z + 2 * j) / p).im = z.im / p := by
      rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      simp
    rw [this]
    exact div_pos hz (Nat.cast_pos.mpr hp.pos)
  have hsum := (hasSum_sum (s := Finset.range p) fun j _ => cuspEtaTwelve_hasSum (him j)).mul_left
    ((p : ℂ)⁻¹)
  have hfun : (fun m : ℕ => (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
      cuspCoefficient m * 𝕢 2 ((z + 2 * j) / p) ^ m) =
      fun m => if p ∣ m then cuspCoefficient m * 𝕢 2 z ^ (m / p) else 0 := by
    funext m
    rw [← Finset.mul_sum, cuspQParamTwo_root_sum hp]
    split_ifs
    · field_simp
    · simp
  rw [hfun] at hsum
  refine (Function.Injective.hasSum_iff (g := fun n : ℕ => p * n)
    (f := fun m : ℕ => if p ∣ m then cuspCoefficient m * 𝕢 2 z ^ (m / p) else 0)
    (fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab) ?_).mpr hsum |>.congr_fun ?_
  · intro m hm
    rw [ite_eq_right]
    rintro ⟨n, rfl⟩
    exact hm ⟨n, rfl⟩
  · intro n
    simp [Nat.mul_div_cancel_left n hp.pos]

/-- The term `p⁵ h(pz)` has the coefficients `[p ∣ n] p⁵ a_{n/p}`. -/
theorem cuspEtaTwelve_dilate_hasSum {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ => (if p ∣ n then (p : ℂ) ^ 5 * cuspCoefficient (n / p) else 0) * 𝕢 2 z ^ n)
      ((p : ℂ) ^ 5 * cuspEtaTwelve (p * z)) := by
  have him : 0 < ((p : ℂ) * z).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < p) hz
  have h := (cuspEtaTwelve_hasSum him).mul_left ((p : ℂ) ^ 5)
  simp_rw [cuspQParamTwo_natCast_mul, ← pow_mul] at h
  refine (Function.Injective.hasSum_iff (g := fun n : ℕ => p * n)
    (f := fun n : ℕ => (if p ∣ n then (p : ℂ) ^ 5 * cuspCoefficient (n / p) else 0) * 𝕢 2 z ^ n)
    (fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab) ?_).mp (h.congr_fun ?_)
  · intro m hm
    rw [ite_eq_right, zero_mul]
    rintro ⟨n, rfl⟩
    exact hm ⟨n, rfl⟩
  · intro n
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hp.pos]
    ring

/-- The Fourier expansion of the Hecke image `cuspHeckeImage p`. -/
theorem cuspHeckeImage_hasSum {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ => cuspHeckeCoefficient p n * 𝕢 2 z ^ n) (cuspHeckeImage p z) := by
  have h := (cuspEtaTwelve_average_hasSum hp hz).add (cuspEtaTwelve_dilate_hasSum hp hz)
  refine h.congr_fun fun n => ?_
  rw [cuspHeckeCoefficient, add_mul]

/-- For an odd prime `p`, the Hecke coefficients vanish at even indices. -/
theorem cuspHeckeCoefficient_of_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    (hn : 2 ∣ n) : cuspHeckeCoefficient p n = 0 := by
  rw [cuspHeckeCoefficient, cuspCoefficient_of_two_dvd (dvd_mul_of_dvd_right hn p)]
  split_ifs with hpn
  · obtain ⟨k, rfl⟩ := hn
    have hcop : Nat.Coprime p 2 :=
      (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    have hk : p ∣ k := hcop.dvd_of_dvd_mul_left hpn
    obtain ⟨l, rfl⟩ := hk
    rw [show 2 * (p * l) = p * (2 * l) by ring, Nat.mul_div_cancel_left _ hp.pos,
      cuspCoefficient_even, mul_zero, add_zero]
  · rw [add_zero]

/-- The constant Hecke coefficient vanishes. -/
theorem cuspHeckeCoefficient_zero (p : ℕ) : cuspHeckeCoefficient p 0 = 0 := by
  simp [cuspHeckeCoefficient, cuspCoefficient_zero]

/-- The first Hecke coefficient is `a_p`. -/
theorem cuspHeckeCoefficient_one {p : ℕ} (hp : p.Prime) :
    cuspHeckeCoefficient p 1 = cuspCoefficient p := by
  rw [cuspHeckeCoefficient, mul_one, ite_eq_right (Nat.Prime.not_dvd_one hp), add_zero]

/-- The Hecke image changes sign under `z ↦ z + 1`. -/
theorem cuspHeckeImage_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {z : ℂ} (hz : 0 < z.im) :
    cuspHeckeImage p (z + 1) = -cuspHeckeImage p z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have h1 := cuspHeckeImage_hasSum hp hz1
  have h2 := (cuspHeckeImage_hasSum hp hz).neg
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [cuspQParamTwo_add_one]
  rcases Nat.even_or_odd n with hn | hn
  · rw [cuspHeckeCoefficient_of_two_dvd hp hp2 (even_iff_two_dvd.mp hn)]
    simp
  · rw [hn.neg_pow]
    ring

/-- A series in `e^{πiτ}` that vanishes on the upper half-plane has zero coefficients. -/
theorem cuspQParamTwo_coeff_eq_zero {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * 𝕢 2 τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hs : ∀ τ : ℍ, HasSum (fun m => d (m + n) • 𝕢 2 τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq := cuspQParamTwo_ne_zero (τ : ℂ)
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hfin : ∑ i ∈ Finset.range n, d i * 𝕢 2 τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hfin, sub_zero] at h1
      have h2 := h1.div_const (𝕢 2 τ ^ n)
      rw [zero_div] at h2
      refine h2.congr_fun fun m => ?_
      rw [smul_eq_mul, pow_add]
      field_simp
    have hlim := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion (h := 2) (by norm_num) hs
    rw [zero_add] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)

end
end PersymmetricExtremals.Chains.SineContinuum
