import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeighted
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDen
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentBase
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ0
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ2
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ3
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ4
import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateBasis
import PersymmetricExtremals.Chains.SineContinuum.PeriodRationalCertificate

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessCoefficientsJ : ℕ → ℕ → ℚ
  | 0 => periodWitnessCoefficientsJ0
  | 1 => periodWitnessCoefficientsJ1
  | 2 => periodWitnessCoefficientsJ2
  | 3 => periodWitnessCoefficientsJ3
  | 4 => periodWitnessCoefficientsJ4
  | _ => fun _ => 0

def periodWitnessTruncatedCoefficients (n : ℕ) : ℕ → ℚ :=
  periodBasisGroupedMoment periodWitnessCoefficientsBase periodWitnessCoefficientsJ n

theorem periodWitnessTruncatedIntegral (n : ℕ) (hn : n ≤ 4) :
    periodWeightedPolynomialIntegral (periodRatWeightProduct n) =
      ∑ b ∈ Finset.range 4, (periodWitnessTruncatedCoefficients n b:ℝ)*Real.log (2:ℝ)^b := by
  apply periodWeightedPolynomialIntegral_from_basis 4 n periodWitnessCoefficientsBase periodWitnessCoefficientsJ
  · exact periodWitnessMomentBase_exact.1
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact periodWitnessMomentJ0_exact.1
    · exact periodWitnessMomentJ1_exact.1
    · exact periodWitnessMomentJ2_exact.1
    · exact periodWitnessMomentJ3_exact.1
    · exact periodWitnessMomentJ4_exact.1
  · exact periodWitnessMomentBase_exact.2
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact periodWitnessMomentJ0_exact.2
    · exact periodWitnessMomentJ1_exact.2
    · exact periodWitnessMomentJ2_exact.2
    · exact periodWitnessMomentJ3_exact.2
    · exact periodWitnessMomentJ4_exact.2


def periodWitnessLower (n : ℕ) : ℚ :=
  periodRationalLowerFromMoment n (periodLogPolynomialLower 4 (periodWitnessTruncatedCoefficients n))

def periodWitnessUpper (n : ℕ) : ℚ :=
  periodRationalUpperFromMoment n (periodLogPolynomialUpper 4 (periodWitnessTruncatedCoefficients n))

theorem periodWitnessModeBounds (n : ℕ) (hn : n ≤ 4) :
    (periodWitnessLower n:ℝ) ≤ Real.pi*profileXi n ∧ Real.pi*profileXi n ≤ (periodWitnessUpper n:ℝ) :=
  profileXi_rational_period_bounds_of_moments n
    (periodTruncatedMoment_bounds_from_polynomial 4 n (periodWitnessTruncatedCoefficients n)
      (periodWitnessTruncatedIntegral n hn))

def periodWitnessExpectedRounded : ℕ → ℚ
  | 1 => -264/100
  | 2 => -311/100
  | 3 => -306/100
  | 4 => -292/100
  | _ => 0

theorem periodWitnessWidthAndRounding (n : ℕ) (hn₀ : 1 ≤ n) (hn₁ : n ≤ 4) :
    periodWitnessUpper n-periodWitnessLower n < 1/1000 ∧
    periodWitnessExpectedRounded n-1/200 < periodWitnessLower n ∧
    periodWitnessUpper n < periodWitnessExpectedRounded n+1/200 := by
  have h : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms periodWitnessModeBounds
#print axioms periodWitnessWidthAndRounding

end PersymmetricExtremals.Chains.SineContinuum
