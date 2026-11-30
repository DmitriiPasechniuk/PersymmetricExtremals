import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorCheck0
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorCheck1
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorCheck2
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorCheck3
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorCheck4
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorCheck5
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorCheck6
import PersymmetricExtremals.Chains.SineContinuum.PeriodWitnessFactorAssembly
import PersymmetricExtremals.Chains.SineContinuum.PeriodIntegerProductCertificate
import PersymmetricExtremals.Chains.SineContinuum.PeriodCertificateTerms

namespace PersymmetricExtremals.Chains.SineContinuum

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem periodBasePolynomial :
    periodIntegerPolynomial periodWitnessBase =
      periodIntegerPolynomial periodWitnessSA * periodIntegerPolynomial periodWitnessBSquare := by
  have h : ∀ pair ∈ periodBaseSlices, periodTermsMul pair.1 periodWitnessBSquare = pair.2 := by
    intro pair hp
    simp only [periodBaseSlices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact periodBaseCheck0
    · exact periodBaseCheck1
    · exact periodBaseCheck2
    · exact periodBaseCheck3
    · exact periodBaseCheck4
    · exact periodBaseCheck5
    · exact periodBaseCheck6
    · exact periodBaseCheck7
    · exact periodBaseCheck8
    · exact periodBaseCheck9
    · exact periodBaseCheck10
    · exact periodBaseCheck11
  simpa only [periodBaseInputs,periodBaseOutputs] using
    periodIntegerPolynomial_checked_product periodWitnessBSquare periodBaseSlices h

theorem periodBasisProduct_checked :
    periodIntegerPolynomial periodWitnessBase =
      periodIntegerPolynomial periodWitnessS *
        (periodIntegerPolynomial periodWitnessA)^2 *
        (periodIntegerPolynomial periodWitnessB)^2 := by
  rw [periodBasePolynomial, ← periodBasisSASquared, ← periodBasisASquared, ← periodBasisBSquared]
  simp only [periodIntegerPolynomial_mul, pow_two]

#print axioms periodBasisProduct_checked

theorem periodBasisBase_exact :
    periodIntegerPolynomial periodWitnessBase =
      MvPolynomial.C (101374692842769733763833650167472569985010802427344118546279432406890280869049648876283807499363962830521581931974096576737925952094438290011462549046405578498501496001001047768987074071752225358325840238587933244784640000:ℚ) *
        (periodRatTruncatedS*periodRatTruncatedA^2*periodRatTruncatedB^2) := by
  have h : periodIntegerPolynomial periodWitnessBase = periodIntegerPolynomial periodIntegerBase := by
    rw [periodBasisProduct_checked,periodIntegerBase,periodIntegerPolynomial_mul,periodIntegerPolynomial_mul,
      periodIntegerPolynomial_pow,periodIntegerPolynomial_pow,
      periodSqrtFactorIdentified,periodRegularFactorIdentified,periodLogarithmicFactorIdentified]
  rw [h]
  unfold periodIntegerPolynomial
  rw [periodIntegerBase_polynomial,periodBaseScaleIdentified]

#print axioms periodBasisBase_exact

end PersymmetricExtremals.Chains.SineContinuum
