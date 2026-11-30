import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorData
import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodBasisSASquared :
    periodTermsMul periodWitnessS periodWitnessASquare = periodWitnessSA := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
