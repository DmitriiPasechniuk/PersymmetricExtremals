import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ0Arithmetic
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeighted
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDen

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessCoefficientsJ0 : ℕ → ℚ :=
  periodIntegerWitnessCoefficient periodWitnessMomentDenominator (31690246949296205819222901112671898021758023955365339337068100036353713194966553456911783198110631176467031109153019685414326882596949437671413115953531573705668463439478036653626714780152062665438554946428609120381418547333237493989376000000:ℚ) periodWitnessNumeratorsJ0

theorem periodWitnessMomentJ0_exact :
    MeasureTheory.IntegrableOn (periodWeightedPolynomialValue (periodRatWeightedJ 0)) (Set.Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral (periodRatWeightedJ 0) =
        ∑ b ∈ Finset.range 4, (periodWitnessCoefficientsJ0 b:ℝ)*Real.log (2:ℝ)^b := by
  exact periodWeightedPolynomial_from_integer_witness (periodRatWeightedJ 0) periodWitnessWeightedJ0 (by norm_num)
    (by simpa only [periodRatProductBase] using periodWeightedJ0Exact)
    192 3 4 periodWitnessMomentDenominator_exact periodWitnessDegreesJ0
    periodWitnessNumeratorsJ0 periodWitnessNumeratorsJ0_exact

end PersymmetricExtremals.Chains.SineContinuum
