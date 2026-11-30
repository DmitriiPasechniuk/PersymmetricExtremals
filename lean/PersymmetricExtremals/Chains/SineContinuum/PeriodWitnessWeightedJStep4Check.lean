import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData4
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData8
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData9
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodWeightedJStep4Check :
    periodTermsAdd (periodTermsMul (periodIntegerConstant 30010090505042814566400) periodWitnessBaseXSquare) (periodTermsMul (periodIntegerConstant 7) (periodTermsMul periodWitnessY periodWitnessWeightedJ3)) = periodWitnessWeightedJ4 := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
