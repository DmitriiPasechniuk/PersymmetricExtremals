import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ1Arithmetic
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeighted
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDen

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessCoefficientsJ1 : ℕ → ℚ :=
  periodIntegerWitnessCoefficient periodWitnessMomentDenominator (63380493898592411638445802225343796043516047910730678674136200072707426389933106913823566396221262352934062218306039370828653765193898875342826231907063147411336926878956073307253429560304125330877109892857218240762837094666474987978752000000:ℚ) periodWitnessNumeratorsJ1

theorem periodWitnessMomentJ1_exact :
    MeasureTheory.IntegrableOn (periodWeightedPolynomialValue (periodRatWeightedJ 1)) (Set.Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral (periodRatWeightedJ 1) =
        ∑ b ∈ Finset.range 4, (periodWitnessCoefficientsJ1 b:ℝ)*Real.log (2:ℝ)^b := by
  exact periodWeightedPolynomial_from_integer_witness (periodRatWeightedJ 1) periodWitnessWeightedJ1 (by norm_num)
    (by simpa only [periodRatProductBase] using periodWeightedJ1Exact)
    192 3 4 periodWitnessMomentDenominator_exact periodWitnessDegreesJ1
    periodWitnessNumeratorsJ1 periodWitnessNumeratorsJ1_exact

end PersymmetricExtremals.Chains.SineContinuum
