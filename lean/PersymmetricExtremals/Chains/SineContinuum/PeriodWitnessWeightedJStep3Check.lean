import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData4
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData7
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData8
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodWeightedJStep3Check :
    periodTermsAdd (periodTermsMul (periodIntegerConstant 5001681750840469094400) periodWitnessBaseXSquare) (periodTermsMul (periodIntegerConstant 5) (periodTermsMul periodWitnessY periodWitnessWeightedJ2)) = periodWitnessWeightedJ3 := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
