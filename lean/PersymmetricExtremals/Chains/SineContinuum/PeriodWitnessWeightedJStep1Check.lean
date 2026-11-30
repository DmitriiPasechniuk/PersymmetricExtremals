import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData4
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData5
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData6
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodWeightedJStep1Check :
    periodTermsAdd (periodTermsMul (periodIntegerConstant 625210218855058636800) periodWitnessBaseXSquare) (periodTermsMul (periodIntegerConstant 1) (periodTermsMul periodWitnessY periodWitnessWeightedJ0)) = periodWitnessWeightedJ1 := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
