import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessY : PeriodTermsOver ℤ :=
  [
    (⟨1, 0, 0⟩, 2),
    (⟨2, 0, 0⟩, -1)
  ]

end PersymmetricExtremals.Chains.SineContinuum
