import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorData
import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateTerms

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodLogarithmicFactorIdentified :
    periodIntegerLogarithmicFactor = periodWitnessB := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
