import PersymmetricExtremals.Finite.CosineLegendreEnergyComparison

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
noncomputable section

theorem cSin_pos : 0 < cSin := by
  have hI : IntervalIntegrable (fun s => (angularDensity s)^2) volume 0 π :=
    angularDensity_sq_continuousOn.intervalIntegrable_of_Icc pi_pos.le
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on hI
    (fun s hs => by
      have h₁ := (leftMode_log_upper ⟨hs.1.le,hs.2⟩).1
      have h₂ := (rightMode_log_upper ⟨hs.1,hs.2.le⟩).1
      have h₃ := sin_pos_of_pos_of_lt_pi hs.1 hs.2
      unfold angularDensity
      exact sq_pos_of_pos (mul_pos (mul_pos h₃ (zero_lt_one.trans_le h₁)) (zero_lt_one.trans_le h₂)))
    pi_pos
  rw [angularDensity_sq_integral] at h
  exact pos_of_mul_pos_right h pi_pos.le

theorem canonical_half_energy_error {β : ℝ} (hβ : -1 < β) (hb : β = -1/2 ∨ β = 1/2) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      |(persymmetricJacobi β hβ n).val.energy/(cSin*(shiftedSize β (n+1))^3)-1| ≤
        C*log ((n:ℝ)+1)/((n:ℝ)+1)^2 := by
  obtain ⟨A,hA,hA'⟩ := shiftedModel_energy_comparison hβ
  let C := A/(cSin*(3/4)^3)
  have hc := cSin_pos
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn
  let N := shiftedSize β (n+1)
  let k := (n:ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN : (3/4)*k ≤ N := by
    dsimp [N,k,shiftedSize]
    push_cast
    linarith only [hβ,Nat.cast_nonneg (α := ℝ) n]
  have hN' : 0 < N := (mul_pos (by norm_num) hk).trans_le hN
  have hpos : 0 < cSin*N^3 := mul_pos hc (pow_pos hN' _)
  rw [← shiftedModel_half hβ hb]
  change |(shiftedModel hβ n).energy/(cSin*N^3)-1| ≤ C*log k/k^2
  rw [show (shiftedModel hβ n).energy/(cSin*N^3)-1 =
      ((shiftedModel hβ n).energy-cSin*N^3)/(cSin*N^3) by field_simp [hpos.ne'],
    abs_div,abs_of_pos hpos]
  have hden : 0 < cSin*((3/4)*k)^3 := by positivity
  calc
    _ ≤ (A*k*log k)/(cSin*N^3) := div_le_div_of_nonneg_right (hA' n hn) hpos.le
    _ ≤ (A*k*log k)/(cSin*((3/4)*k)^3) :=
      div_le_div_of_nonneg_left (by have := log_nonneg hk'; positivity) hden
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 3) hc.le)
    _ = _ := by
      dsimp only [C]
      field_simp [hc.ne',hk.ne']

end
end PersymmetricExtremals.Finite.CosineModel
