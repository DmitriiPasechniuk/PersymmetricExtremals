import PersymmetricExtremals.Chains.SineContinuum.PeriodTermData

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def periodWitnessX : PeriodTermsOver ℤ :=
  [
    (⟨0, 0, 0⟩, 1),
    (⟨1, 0, 0⟩, -1)
  ]

end PersymmetricExtremals.Chains.SineContinuum
