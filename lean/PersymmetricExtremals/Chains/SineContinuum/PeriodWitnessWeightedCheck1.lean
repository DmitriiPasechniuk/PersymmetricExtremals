import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData0
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData3
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData4
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodBaseXSquareCheck :
    periodTermsMul periodWitnessBaseX periodWitnessX = periodWitnessBaseXSquare := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
