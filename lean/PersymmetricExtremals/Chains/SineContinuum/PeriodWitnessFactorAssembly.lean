import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorData
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice0
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice2
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice3
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice4
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice5
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice6
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice7
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice8
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice9
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice10
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorSlice11
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodBaseSlices : List (PeriodTermsOver ℤ × PeriodTermsOver ℤ) :=
  [(periodBaseL0, periodBaseR0), (periodBaseL1, periodBaseR1), (periodBaseL2, periodBaseR2), (periodBaseL3, periodBaseR3), (periodBaseL4, periodBaseR4), (periodBaseL5, periodBaseR5), (periodBaseL6, periodBaseR6), (periodBaseL7, periodBaseR7), (periodBaseL8, periodBaseR8), (periodBaseL9, periodBaseR9), (periodBaseL10, periodBaseR10), (periodBaseL11, periodBaseR11)]

theorem periodBaseInputs :
    periodIntegerTermsFold (periodBaseSlices.map Prod.fst) = periodWitnessSA := by
  decide +kernel


theorem periodBaseOutputs :
    periodIntegerTermsFold (periodBaseSlices.map Prod.snd) = periodWitnessBase := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
