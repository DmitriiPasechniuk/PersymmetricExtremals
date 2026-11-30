import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentBaseArithmetic
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeighted
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDen

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessCoefficientsBase : ℕ → ℚ :=
  periodIntegerWitnessCoefficient periodWitnessMomentDenominator (101374692842769733763833650167472569985010802427344118546279432406890280869049648876283807499363962830521581931974096576737925952094438290011462549046405578498501496001001047768987074071752225358325840238587933244784640000:ℚ) periodWitnessNumeratorsBase

theorem periodWitnessMomentBase_exact :
    MeasureTheory.IntegrableOn (periodWeightedPolynomialValue periodRatProductBase) (Set.Ioo (0:ℝ) 1) ∧
      periodWeightedPolynomialIntegral periodRatProductBase =
        ∑ b ∈ Finset.range 4, (periodWitnessCoefficientsBase b:ℝ)*Real.log (2:ℝ)^b := by
  exact periodWeightedPolynomial_from_integer_witness periodRatProductBase periodWitnessBase (by norm_num)
    (by simpa only [periodRatProductBase] using periodBasisBase_exact)
    192 3 4 periodWitnessMomentDenominator_exact periodWitnessDegreesBase
    periodWitnessNumeratorsBase periodWitnessNumeratorsBase_exact

end PersymmetricExtremals.Chains.SineContinuum
