import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateTerms

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodInitialJScaleIdentified :
    periodTruncatedInitialJDenominator = (312605109427529318400:ℚ) := by
  decide +kernel

end PersymmetricExtremals.Chains.SineContinuum
