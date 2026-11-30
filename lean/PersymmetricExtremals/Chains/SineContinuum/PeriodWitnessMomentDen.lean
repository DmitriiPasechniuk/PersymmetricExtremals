import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessMomentDenValue
import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateBasis

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodWitnessMomentDenominator_exact :
    periodWitnessMomentDenominator = periodMomentCommonDenominator 192 3 := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
