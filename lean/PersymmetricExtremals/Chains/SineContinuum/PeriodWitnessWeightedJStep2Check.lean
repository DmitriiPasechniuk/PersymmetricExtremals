import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData4
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData6
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData7
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodWeightedJStep2Check :
    periodTermsAdd (periodTermsMul (periodIntegerConstant 1250420437710117273600) periodWitnessBaseXSquare) (periodTermsMul (periodIntegerConstant 3) (periodTermsMul periodWitnessY periodWitnessWeightedJ1)) = periodWitnessWeightedJ2 := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
