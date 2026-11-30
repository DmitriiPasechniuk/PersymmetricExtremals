import PersymmetricExtremals.Chains.SineContinuum.CuspEtaSign
import PersymmetricExtremals.Chains.SineContinuum.CuspHeckeSeries

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups

noncomputable section

/-- The function `η¹²` changes sign under `z ↦ z + 1`. -/
theorem cuspEtaTwelve_add_one (z : ℂ) : cuspEtaTwelve (z + 1) = -cuspEtaTwelve z := by
  rw [cuspEtaTwelve_eq_cuspG, cuspEtaTwelve_eq_cuspG, add_div, cuspG_add_half]

/-- For `[[a, b], [c, d]] ∈ SL(2, ℤ)` with `ab + cd + bc` odd, `η¹²` transforms with sign `-1`. -/
theorem cuspEtaTwelve_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (hodd : Odd (a * b + c * d + b * c)) {w u v : ℂ} (hw : 0 < w.im)
    (hv : (c : ℂ) * w + d = v) (hu : ((a : ℂ) * w + b) / v = u) :
    cuspEtaTwelve u = -(v ^ 6 * cuspEtaTwelve w) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  let τ : ℍ := ⟨w, hw⟩
  have h := etaTwelve_smul γ τ
  have hcoe : ((γ • τ : ℍ) : ℂ) = u := by
    rw [coe_specialLinearGroup_apply, ← hu, ← hv]
    simp [γ, τ]
  have hsign : etaTwelveSign γ = -1 := by
    have h' : etaTwelveSign γ = (-1 : ℂ) ^ (a * b + c * d + b * c).natAbs := by
      simp [etaTwelveSign, γ]
    rw [h']
    exact (Int.natAbs_odd.mpr hodd).neg_one_pow
  have hden : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) = v := by
    rw [← hv]
    simp [γ, τ]
  rw [hcoe, hsign, hden] at h
  rw [cuspEtaTwelve, cuspEtaTwelve, h]
  ring

/-- The inversion formula `h(-1/z) = -z⁶ h(z)` for `h = η¹²`. -/
theorem cuspEtaTwelve_S {z : ℂ} (hz : 0 < z.im) :
    cuspEtaTwelve (-1 / z) = -(z ^ 6 * cuspEtaTwelve z) :=
  cuspEtaTwelve_moebius (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) ⟨-1, by norm_num⟩ hz
    (by push_cast; ring) (by push_cast; ring)

private theorem four_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact h')))

private theorem natCast_ne_zero_zmod {p j : ℕ} (hj0 : j ≠ 0) (hjp : j < p) :
    (j : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hj0 (Nat.eq_zero_of_dvd_of_lt h hjp)

/-- The representative in `[0, p)` of `j'` with `4 j j' ≡ -1 (mod p)`. -/
def cuspHeckeIndex (p j : ℕ) : ℕ := (-(4 * (j : ZMod p))⁻¹ : ZMod p).val

/-- The index `cuspHeckeIndex p j` reduces to `-(4j)⁻¹` modulo `p`. -/
theorem cuspHeckeIndex_cast {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((cuspHeckeIndex p j : ℕ) : ZMod p) = -(4 * (j : ZMod p))⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ZMod.natCast_zmod_val _

/-- The index `cuspHeckeIndex p j` lies in `[0, p)`. -/
theorem cuspHeckeIndex_lt {p : ℕ} (hp : p.Prime) (j : ℕ) : cuspHeckeIndex p j < p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ZMod.val_lt _

/-- For `0 < j < p` the index `cuspHeckeIndex p j` is nonzero. -/
theorem cuspHeckeIndex_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {j : ℕ} (hj0 : j ≠ 0)
    (hjp : j < p) : cuspHeckeIndex p j ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cuspHeckeIndex, Ne, ZMod.val_eq_zero, neg_eq_zero, inv_eq_zero]
  exact mul_ne_zero (four_ne_zero_zmod hp hp2) (natCast_ne_zero_zmod hj0 hjp)

/-- The map `j ↦ cuspHeckeIndex p j` is an involution on `[0, p)`. -/
theorem cuspHeckeIndex_involutive {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {j : ℕ} (hjp : j < p) :
    cuspHeckeIndex p (cuspHeckeIndex p j) = j := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 := four_ne_zero_zmod hp hp2
  rw [cuspHeckeIndex, cuspHeckeIndex_cast hp, mul_neg, inv_neg, neg_neg, mul_inv, inv_inv,
    ← mul_assoc, inv_mul_cancel₀ h4, one_mul, ZMod.val_natCast_of_lt hjp]

/-- For `0 < j < p`, `p` divides `1 + 4 j j'` with `j' = cuspHeckeIndex p j`. -/
theorem cuspHeckeIndex_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {j : ℕ} (hj0 : j ≠ 0)
    (hjp : j < p) : p ∣ 1 + 4 * j * cuspHeckeIndex p j := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [cuspHeckeIndex_cast hp, mul_neg,
    mul_inv_cancel₀ (mul_ne_zero (four_ne_zero_zmod hp hp2) (natCast_ne_zero_zmod hj0 hjp)),
    add_neg_cancel]

/-- The term `h((-1/z + 2j)/p)` of the Hecke image at `-1/z` equals `-z⁶ h((z + 2j')/p)`. -/
theorem cuspEtaTwelve_hecke_term {p j j' b : ℕ} (hb : 1 + 4 * j * j' = p * b) {z : ℂ}
    (hz : 0 < z.im) :
    cuspEtaTwelve ((-1 / z + 2 * j) / p) = -(z ^ 6 * cuspEtaTwelve ((z + 2 * j') / p)) := by
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, zero_mul] at hb
      omega
    · exact h
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hbZ : (1 + 4 * j * j' : ℤ) = p * b := by exact_mod_cast hb
  have hbC : (1 + 4 * j * j' : ℂ) = p * b := by exact_mod_cast hb
  have hw : 0 < ((z + 2 * j') / p).im := by
    have : ((z + 2 * j') / p).im = z.im / p := by
      rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      simp
    rw [this]
    exact div_pos hz (Nat.cast_pos.mpr hp)
  refine cuspEtaTwelve_moebius (a := 2 * j) (b := -b) (c := p) (d := -(2 * j'))
    (by linear_combination (-1 : ℤ) * hbZ)
    ⟨-(j * b + p * j' + 2 * j * j') - 1, by linear_combination hbZ⟩ hw ?_ ?_
  · push_cast
    field_simp
    ring
  · push_cast
    field_simp
    linear_combination hbC

/-- The Hecke image transforms like `η¹²` under `z ↦ -1/z`: `F(-1/z) = -z⁶ F(z)`. -/
theorem cuspHeckeImage_S {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {z : ℂ} (hz : 0 < z.im) :
    cuspHeckeImage p (-1 / z) = -(z ^ 6 * cuspHeckeImage p z) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hsplit (f : ℕ → ℂ) :
      ∑ j ∈ Finset.range p, f j = f 0 + ∑ j ∈ (Finset.range p).erase 0, f j :=
    (Finset.add_sum_erase _ f h0).symm
  have hmem {j : ℕ} : j ∈ (Finset.range p).erase 0 ↔ j ≠ 0 ∧ j < p := by
    rw [Finset.mem_erase, Finset.mem_range]
  have hterm : ∀ j ∈ (Finset.range p).erase 0, cuspEtaTwelve ((-1 / z + 2 * j) / p) =
      -(z ^ 6 * cuspEtaTwelve ((z + 2 * (cuspHeckeIndex p j : ℕ)) / p)) := by
    intro j hj
    obtain ⟨hj0, hjp⟩ := hmem.mp hj
    obtain ⟨b, hb⟩ := cuspHeckeIndex_dvd hp hp2 hj0 hjp
    exact cuspEtaTwelve_hecke_term hb hz
  have hperm : ∑ j ∈ (Finset.range p).erase 0,
      cuspEtaTwelve ((z + 2 * (cuspHeckeIndex p j : ℕ)) / p) =
      ∑ j ∈ (Finset.range p).erase 0, cuspEtaTwelve ((z + 2 * j) / p) := by
    refine Finset.sum_nbij' (cuspHeckeIndex p) (cuspHeckeIndex p) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj0, hjp⟩ := hmem.mp hj
      exact hmem.mpr ⟨cuspHeckeIndex_ne_zero hp hp2 hj0 hjp, cuspHeckeIndex_lt hp j⟩
    · intro j hj
      obtain ⟨hj0, hjp⟩ := hmem.mp hj
      exact hmem.mpr ⟨cuspHeckeIndex_ne_zero hp hp2 hj0 hjp, cuspHeckeIndex_lt hp j⟩
    · intro j hj
      exact cuspHeckeIndex_involutive hp hp2 (hmem.mp hj).2
    · intro j hj
      exact cuspHeckeIndex_involutive hp hp2 (hmem.mp hj).2
    · intro j _
      rfl
  have hA : cuspEtaTwelve ((-1 / z + 2 * ((0 : ℕ) : ℂ)) / p) =
      -(((p : ℂ) * z) ^ 6 * cuspEtaTwelve (p * z)) := by
    have hpz : 0 < ((p : ℂ) * z).im := by simpa [Complex.mul_im] using mul_pos hppos hz
    rw [show (-1 / z + 2 * ((0 : ℕ) : ℂ)) / p = -1 / (p * z) by push_cast; field_simp; ring]
    exact cuspEtaTwelve_S hpz
  have hB : cuspEtaTwelve (p * (-1 / z)) =
      -((z / p) ^ 6 * cuspEtaTwelve ((z + 2 * ((0 : ℕ) : ℂ)) / p)) := by
    have hzp : 0 < (z / p).im := by
      rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      exact div_pos hz hppos
    rw [show (p : ℂ) * (-1 / z) = -1 / (z / p) by field_simp,
      show (z + 2 * ((0 : ℕ) : ℂ)) / p = z / p by push_cast; ring]
    exact cuspEtaTwelve_S hzp
  unfold cuspHeckeImage
  rw [hsplit, hsplit, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, hperm,
    hA, hB]
  field_simp
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
