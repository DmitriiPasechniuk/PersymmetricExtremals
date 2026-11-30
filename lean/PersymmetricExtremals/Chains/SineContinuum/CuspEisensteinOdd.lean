import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import PersymmetricExtremals.Chains.SineContinuum.CuspEisensteinMellin

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Finset
open scoped Real

noncomputable section

def sigmaFive := ArithmeticFunction.sigma 5

def dilatedSigmaFive (a n : ℕ) : ℕ :=
  if a ∣ n then sigmaFive (n/a) else 0

/-- The divisor sum restricted to positive odd exponents. -/
def oddSigmaFive (n : ℕ) : ℕ :=
  if Odd n then sigmaFive n else 0

theorem oddSigmaFive_of_odd {n : ℕ} (hn : Odd n) :
    oddSigmaFive n = ArithmeticFunction.sigma 5 n := by
  simp [oddSigmaFive, sigmaFive, hn]

theorem oddSigmaFive_of_even {n : ℕ} (hn : Even n) : oddSigmaFive n = 0 := by
  simp [oddSigmaFive, Nat.not_odd_iff_even.mpr hn]

private theorem sigmaFive_primePower_succ (k : ℕ) :
    sigmaFive (2^(k+1)) = sigmaFive (2^k)+32^(k+1) := by
  unfold sigmaFive
  rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two, Finset.sum_range_succ,
    show 2 ^ ((k+1)*5) = 32^(k+1) by rw [Nat.mul_comm, pow_mul]; rfl]

private theorem sigmaFive_at_odd_dilation (k m : ℕ) (hm : Odd m) :
    sigmaFive (2^k*m) = sigmaFive (2^k) * sigmaFive m := by
  have h₀ : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (h₀.pow_left k)

private theorem sigmaFive_odd_filter (n : ℕ) :
    (sigmaFive n : ℂ) - 33*(dilatedSigmaFive 2 n:ℂ) +
      32*(dilatedSigmaFive 4 n:ℂ) = oddSigmaFive n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [sigmaFive,dilatedSigmaFive,oddSigmaFive]
  obtain ⟨k,m,hm,hmEq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have htwo : ¬2∣m := fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
  have hfour : ¬4∣m := fun h => htwo ((by decide : 2∣4).trans h)
  rcases k with _ | k
  · simp only [pow_zero, one_mul] at hmEq
    rw [hmEq]
    simp [oddSigmaFive,hm,dilatedSigmaFive,htwo,hfour]
  · rcases k with _ | k
    · have he : n = 2*m := by simpa using hmEq
      have hn₀ : Even n := even_iff_two_dvd.mpr ⟨m,he⟩
      have hn₂ : 2∣n := ⟨m,he⟩
      have hn₄ : ¬4∣n := by
        rintro ⟨j,hj⟩
        exact htwo ⟨j, by omega⟩
      have hdiv : n/2=m := by omega
      have hσ : sigmaFive n = 33*sigmaFive m := by
        rw [he, show 2*m = 2^1*m by norm_num, sigmaFive_at_odd_dilation 1 m hm,
          sigmaFive_primePower_succ 0]
        norm_num [sigmaFive, ArithmeticFunction.sigma_one]
      simp [hσ,oddSigmaFive,Nat.not_odd_iff_even.mpr hn₀,dilatedSigmaFive,hn₂,hn₄,hdiv]
    · have he₂ : n = 2*(2^(k+1)*m) := by rw [hmEq,pow_succ]; ring
      have he₄ : n = 4*(2^k*m) := by rw [hmEq,pow_succ,pow_succ]; ring
      have hn₂ : 2∣n := ⟨_,he₂⟩
      have hn₄ : 4∣n := ⟨_,he₄⟩
      have hn₀ : Even n := even_iff_two_dvd.mpr hn₂
      have hd₂ : n/2 = 2^(k+1)*m := by omega
      have hd₄ : n/4 = 2^k*m := by omega
      have hσ := sigmaFive_primePower_succ (k+1)
      have hσ' := sigmaFive_primePower_succ k
      have hpow : (32:ℕ)^(k+1+1)=32*32^(k+1) := by rw [pow_succ,mul_comm]
      have hrel : sigmaFive (2^(k+1+1)) + 32*sigmaFive (2^k) =
          33*sigmaFive (2^(k+1)) := by
        rw [hσ,hpow,hσ']
        ring
      rw [oddSigmaFive_of_even hn₀]
      have hD2 : dilatedSigmaFive 2 n = sigmaFive (2^(k+1)*m) := by
        simp [dilatedSigmaFive,hn₂,hd₂]
      have hD4 : dilatedSigmaFive 4 n = sigmaFive (2^k*m) := by
        simp [dilatedSigmaFive,hn₄,hd₄]
      rw [hD2,hD4,hmEq]
      simp only [sigmaFive_at_odd_dilation _ _ hm]
      push_cast
      have hC : (sigmaFive (2^(k+1+1)) : ℂ) + 32*(sigmaFive (2^k):ℂ) =
          33*(sigmaFive (2^(k+1)):ℂ) := by exact_mod_cast hrel
      linear_combination (sigmaFive m:ℂ)*hC

/-- Divisor-sum generating series for weight six. -/
def cuspSigmaFiveSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, (sigmaFive n:ℂ)*q^n

theorem cuspSigmaFiveSeries_hasSum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (sigmaFive n:ℂ)*q^n) (cuspSigmaFiveSeries q) := by
  apply Summable.hasSum
  apply (summable_norm_pow_mul_geometric_of_norm_lt_one 6 hq).of_norm_bounded
  intro n
  simp only [norm_mul, norm_natCast,norm_pow]
  have h : (sigmaFive n:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 5 n
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg q) n)

theorem cuspSigmaFiveSeries_dilate {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : 0<a) :
    HasSum (fun n : ℕ => (dilatedSigmaFive a n:ℂ)*q^n) (cuspSigmaFiveSeries (q^a)) := by
  let f (n : ℕ) := a*n
  have hinj : Function.Injective f := by
    intro n m h
    exact Nat.eq_of_mul_eq_mul_left ha h
  refine (hinj.hasSum_iff (fun n hn => ?_)).mp ?_
  · have h : ¬a∣n := by rintro ⟨k,h⟩; exact hn ⟨k,h.symm⟩
    simp [dilatedSigmaFive,h]
  · have hq' : ‖q^a‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
    have h := cuspSigmaFiveSeries_hasSum hq'
    refine h.congr_fun (fun n => ?_)
    dsimp only [f, Function.comp_apply]
    simp only [dilatedSigmaFive, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ ha, pow_mul]

theorem cuspSigmaFiveSeries_oddCombination {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => (oddSigmaFive n:ℂ)*q^n)
      (cuspSigmaFiveSeries q - 33*cuspSigmaFiveSeries (q^2) + 32*cuspSigmaFiveSeries (q^4)) := by
  have hσ := cuspSigmaFiveSeries_hasSum hq
  have hσ₂ := cuspSigmaFiveSeries_dilate hq (by decide : 0<2)
  have hσ₄ := cuspSigmaFiveSeries_dilate hq (by decide : 0<4)
  have h := (hσ.sub (hσ₂.mul_left 33)).add (hσ₄.mul_left 32)
  refine h.congr_fun fun n => ?_
  symm
  change
    (sigmaFive n:ℂ)*q^n - 33*((dilatedSigmaFive 2 n:ℂ)*q^n) +
      32*((dilatedSigmaFive 4 n:ℂ)*q^n) = _
  rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← add_mul, sigmaFive_odd_filter]

end
end PersymmetricExtremals.Chains.SineContinuum
