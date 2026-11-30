import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessWeightedData2
import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateTerms

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodInitialJIdentified :
    periodIntegerInitialJ = periodWitnessJZero := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
