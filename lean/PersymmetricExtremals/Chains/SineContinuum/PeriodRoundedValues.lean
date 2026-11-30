import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateWitnesses
import PersymmetricExtremals.Chains.SineContinuum.PeriodFirstSlopes

/-! The four rounded values and their first-slope consequences in §6.6. -/

namespace PersymmetricExtremals.Chains.SineContinuum

open Real

theorem period_value_rounding (n : Fin 4) :
    |π*profileXi ((n:ℕ)+1)-(periodWitnessExpectedRounded ((n:ℕ)+1):ℝ)| ≤ 1/200 := by
  have hLo : 1 ≤ (n:ℕ)+1 := by omega
  have hHi : (n:ℕ)+1 ≤ 4 := Nat.succ_le_of_lt n.isLt
  obtain ⟨_,hlo,hhi⟩ := periodWitnessWidthAndRounding ((n:ℕ)+1) hLo hHi
  obtain ⟨hL,hU⟩ := periodWitnessModeBounds ((n:ℕ)+1) hHi
  have hlo' : (periodWitnessExpectedRounded ((n:ℕ)+1):ℝ)-1/200 <
      (periodWitnessLower ((n:ℕ)+1):ℝ) := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).2 hlo
  have hhi' : (periodWitnessUpper ((n:ℕ)+1):ℝ) <
      (periodWitnessExpectedRounded ((n:ℕ)+1):ℝ)+1/200 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).2 hhi
  rw [abs_le]
  exact ⟨by linarith only [hlo',hL],by linarith only [hhi',hU]⟩

theorem period_four_rounded_values :
    |π*profileXi 1-(-264/100)| ≤ 1/200 ∧
    |π*profileXi 2-(-311/100)| ≤ 1/200 ∧
    |π*profileXi 3-(-306/100)| ≤ 1/200 ∧
    |π*profileXi 4-(-292/100)| ≤ 1/200 := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [periodWitnessExpectedRounded] using period_value_rounding 0
  · simpa [periodWitnessExpectedRounded] using period_value_rounding 1
  · simpa [periodWitnessExpectedRounded] using period_value_rounding 2
  · simpa [periodWitnessExpectedRounded] using period_value_rounding 3

theorem profileOmega_first_bounds :
    (1/30 < profileOmega 2-profileOmega 1 ∧ profileOmega 2-profileOmega 1 < 19/500) ∧
    (1/400 < profileOmega 3-profileOmega 2 ∧ profileOmega 3-profileOmega 2 < 1/250) := by
  obtain ⟨h1,h2,h3,_⟩ := period_four_rounded_values
  exact profileOmega_first_bounds_of_enclosures h1 h2 h3

theorem profileXiTilde_four_sub_three :
    1/50 < profileXiTilde 4-profileXiTilde 3 := by
  obtain ⟨_,_,h3,h4⟩ := period_four_rounded_values
  exact profileXiTilde_four_sub_three_of_enclosures h3 h4

end PersymmetricExtremals.Chains.SineContinuum
