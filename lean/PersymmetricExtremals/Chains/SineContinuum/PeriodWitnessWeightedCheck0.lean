import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorData6
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData0
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData3
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodBaseXCheck :
    periodTermsMul periodWitnessBase periodWitnessX = periodWitnessBaseX := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
