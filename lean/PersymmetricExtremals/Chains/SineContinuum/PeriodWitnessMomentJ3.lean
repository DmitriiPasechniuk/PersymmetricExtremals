import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentJ3Arithmetic
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeighted
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDen

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessCoefficientsJ3 : ℕ → ℚ :=
  periodIntegerWitnessCoefficient periodWitnessMomentDenominator (1521131853566217879322699253408251105044385149857536288179268801744978233358394565931765593509310296470417493239344944899887690364653573008227829565769515537872086245094945759374082309447299007941050637428573237778308090271995399711490048000000:ℚ) periodWitnessNumeratorsJ3

theorem periodWitnessMomentJ3_exact :
    MeasureTheory.IntegrableOn (periodWeightedPolynomialValue (periodRatWeightedJ 3)) (Set.Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral (periodRatWeightedJ 3) =
        ∑ b ∈ Finset.range 4, (periodWitnessCoefficientsJ3 b:ℝ)*Real.log (2:ℝ)^b := by
  exact periodWeightedPolynomial_from_integer_witness (periodRatWeightedJ 3) periodWitnessWeightedJ3 (by norm_num)
    (by simpa only [periodRatProductBase] using periodWeightedJ3Exact)
    192 3 4 periodWitnessMomentDenominator_exact periodWitnessDegreesJ3
    periodWitnessNumeratorsJ3 periodWitnessNumeratorsJ3_exact

end PersymmetricExtremals.Chains.SineContinuum
