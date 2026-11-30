import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ4Arithmetic
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeighted
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDen

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessCoefficientsJ4 : ℕ → ℚ :=
  periodIntegerWitnessCoefficient periodWitnessMomentDenominator (12169054828529743034581594027266008840355081198860290305434150413959825866867156527454124748074482371763339945914759559199101522917228584065822636526156124302976689960759566074992658475578392063528405099428585902226464722175963197691920384000000:ℚ) periodWitnessNumeratorsJ4

theorem periodWitnessMomentJ4_exact :
    MeasureTheory.IntegrableOn (periodWeightedPolynomialValue (periodRatWeightedJ 4)) (Set.Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral (periodRatWeightedJ 4) =
        ∑ b ∈ Finset.range 4, (periodWitnessCoefficientsJ4 b:ℝ)*Real.log (2:ℝ)^b := by
  exact periodWeightedPolynomial_from_integer_witness (periodRatWeightedJ 4) periodWitnessWeightedJ4 (by norm_num)
    (by simpa only [periodRatProductBase] using periodWeightedJ4Exact)
    192 3 4 periodWitnessMomentDenominator_exact periodWitnessDegreesJ4
    periodWitnessNumeratorsJ4 periodWitnessNumeratorsJ4_exact

end PersymmetricExtremals.Chains.SineContinuum
