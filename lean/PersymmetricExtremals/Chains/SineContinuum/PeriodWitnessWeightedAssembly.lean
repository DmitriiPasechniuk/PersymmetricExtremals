import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData2
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData5
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice0
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice2
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice3
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice4
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice5
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice6
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedSlice7
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodJZeroProductSlices : List (PeriodTermsOver ℤ × PeriodTermsOver ℤ) :=
  [(periodJZeroProductL0, periodJZeroProductR0), (periodJZeroProductL1, periodJZeroProductR1), (periodJZeroProductL2, periodJZeroProductR2), (periodJZeroProductL3, periodJZeroProductR3), (periodJZeroProductL4, periodJZeroProductR4), (periodJZeroProductL5, periodJZeroProductR5), (periodJZeroProductL6, periodJZeroProductR6), (periodJZeroProductL7, periodJZeroProductR7)]

theorem periodJZeroProductInputs :
    periodIntegerTermsFold (periodJZeroProductSlices.map Prod.fst) = periodWitnessJZero := by
  decide +kernel


theorem periodJZeroProductOutputs :
    periodIntegerTermsFold (periodJZeroProductSlices.map Prod.snd) = periodWitnessWeightedJ0 := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
