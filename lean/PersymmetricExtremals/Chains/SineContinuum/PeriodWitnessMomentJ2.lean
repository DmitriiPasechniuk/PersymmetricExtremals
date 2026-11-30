import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ2Arithmetic
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeighted
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDen

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessCoefficientsJ2 : ℕ → ℚ :=
  periodIntegerWitnessCoefficient periodWitnessMomentDenominator (253521975594369646553783208901375184174064191642922714696544800290829705559732427655294265584885049411736248873224157483314615060775595501371304927628252589645347707515824293229013718241216501323508439571428872963051348378665899951915008000000:ℚ) periodWitnessNumeratorsJ2

theorem periodWitnessMomentJ2_exact :
    MeasureTheory.IntegrableOn (periodWeightedPolynomialValue (periodRatWeightedJ 2)) (Set.Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral (periodRatWeightedJ 2) =
        ∑ b ∈ Finset.range 4, (periodWitnessCoefficientsJ2 b:ℝ)*Real.log (2:ℝ)^b := by
  exact periodWeightedPolynomial_from_integer_witness (periodRatWeightedJ 2) periodWitnessWeightedJ2 (by norm_num)
    (by simpa only [periodRatProductBase] using periodWeightedJ2Exact)
    192 3 4 periodWitnessMomentDenominator_exact periodWitnessDegreesJ2
    periodWitnessNumeratorsJ2 periodWitnessNumeratorsJ2_exact

end PersymmetricExtremals.Chains.SineContinuum
