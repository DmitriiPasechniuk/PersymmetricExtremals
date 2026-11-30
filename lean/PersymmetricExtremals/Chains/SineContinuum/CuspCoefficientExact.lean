import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import PersymmetricExtremals.Chains.SineContinuum.CuspFormEta

namespace PersymmetricExtremals.Chains.SineContinuum

open Complex Filter Finset
open scoped Topology

noncomputable section

private def cuspEulerFormal : PowerSeries ℂ := PowerSeries.pentagonalSeries ℂ

private theorem cuspEulerFormal_coeff_norm (n : ℕ) : ‖(cuspEulerFormal).coeff n‖ ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := h
    rw [cuspEulerFormal,PowerSeries.coeff_pentagonalSeries_pentagonal,Int.coe_negOnePow]
    simp
  · rw [cuspEulerFormal,PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h,norm_zero]
    norm_num

private theorem cuspEulerFormal_eval (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖(cuspEulerFormal^k).coeff n*q^n‖) ∧
    HasSum (fun n : ℕ => (cuspEulerFormal^k).coeff n*q^n) (eulerFunction q^k) := by
  have h₀ : Summable (fun n : ℕ => ‖cuspEulerFormal.coeff n*q^n‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul,norm_pow]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (cuspEulerFormal_coeff_norm n) (pow_nonneg (norm_nonneg q) n)
  induction k with
  | zero =>
    simp only [pow_zero,PowerSeries.coeff_one]
    have ht (n : ℕ) : (if n=0 then (1:ℂ) else 0)*q^n = if n=0 then 1 else 0 := by
      by_cases h : n=0 <;> simp [h]
    simp_rw [ht]
    have h (n : ℕ) : ‖(if n=0 then (1:ℂ) else 0)‖ =
        if n=0 then (1:ℝ) else 0 := by
      by_cases hn : n=0 <;> simp [hn]
    simp_rw [h]
    exact ⟨(hasSum_ite_eq (0:ℕ) (1:ℝ)).summable,hasSum_ite_eq (0:ℕ) (1:ℂ)⟩
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have hterms (n : ℕ) : ((cuspEulerFormal^k)*cuspEulerFormal).coeff n*q^n =
        ∑ p ∈ Finset.antidiagonal n,
          ((cuspEulerFormal^k).coeff p.1*q^p.1)*(cuspEulerFormal.coeff p.2*q^p.2) := by
      rw [PowerSeries.coeff_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mem_antidiagonal.mp hp,pow_add]
      ring
    simp_rw [hterms]
    have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 h₀
    have he : (∑' n : ℕ, cuspEulerFormal.coeff n*q^n) = eulerFunction q :=
      (hasSum_eulerFunction_pentagonalSeries hq).tsum_eq
    rw [ih.2.tsum_eq,he] at h
    have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm ih.1 h₀
    exact ⟨hs,by rw [h]; exact hs.of_norm.hasSum⟩

theorem cuspCoefficient_odd_formal (k : ℕ) :
    cuspCoefficient (2*k+1) = (cuspEulerFormal^12).coeff k := by
  let c := fun n : ℕ => (cuspEulerFormal^12).coeff n
  have hp : HasFPowerSeriesAt cuspEtaProduct (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply hasFPowerSeriesAt_iff'.mpr
    have hball : Metric.ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [hball] with z hz
    have hq : ‖z‖ < 1 := by simpa only [mem_ball_iff_norm,sub_zero] using hz
    have h := (cuspEulerFormal_eval 12 hq).2
    simpa only [sub_zero, FormalMultilinearSeries.coeff_ofScalars,c,smul_eq_mul,mul_comm,
      cuspEtaProduct,eulerFunction_eq_tprod hq] using h
  have hprod : DifferentiableOn ℂ cuspEtaProduct (Metric.ball (0:ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.fun_pow 12
  have ht := ((hprod.analyticOnNhd Metric.isOpen_ball) _ (Metric.mem_ball_self zero_lt_one)).hasFPowerSeriesAt
  have he := congrArg (fun f : FormalMultilinearSeries ℂ ℂ ℂ => f.coeff k)
    (ht.eq_formalMultilinearSeries hp)
  rw [cuspCoefficient_odd]
  simpa only [FormalMultilinearSeries.coeff_ofScalars,c,div_eq_mul_inv,mul_comm] using he

private theorem no_pentagonal_between_two_five {n : ℕ} (h₂ : 2<n) (h₅ : n<5) :
    n ∉ Set.range pentagonal := by
  rintro ⟨k,rfl⟩
  by_cases hk : 2≤k
  · have hl := pentagonal_strictMonoOn.monotoneOn
      (show (2:ℤ) ∈ Set.Ici 0 by norm_num) (show k ∈ Set.Ici 0 by exact le_trans (by norm_num) hk) hk
    rw [show pentagonal (2:ℤ)=5 by decide] at hl
    omega
  by_cases hk' : k≤-2
  · have hl := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0:ℤ) by exact le_trans hk' (by norm_num))
      (show (-2:ℤ) ∈ Set.Iic 0 by norm_num) hk'
    rw [show pentagonal (-2:ℤ)=7 by decide] at hl
    omega
  interval_cases k <;> norm_num [pentagonal] at h₂

private theorem cuspEulerFormal_small_coeff :
    cuspEulerFormal.coeff 0 = 1 ∧ cuspEulerFormal.coeff 1 = -1 ∧
      cuspEulerFormal.coeff 2 = -1 ∧ cuspEulerFormal.coeff 3 = 0 ∧ cuspEulerFormal.coeff 4 = 0 := by
  unfold cuspEulerFormal
  exact ⟨by simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ 0,
    by simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ 1,
    by simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (-1),
    PowerSeries.coeff_pentagonalSeries_eq_zero ℂ (no_pentagonal_between_two_five (by decide) (by decide)),
    PowerSeries.coeff_pentagonalSeries_eq_zero ℂ (no_pentagonal_between_two_five (by decide) (by decide))⟩

private def cuspEtaSmallCoeff : ℕ → ℕ → ℤ
  | 0,n => if n=0 then 1 else 0
  | k+1,n => cuspEtaSmallCoeff k n - (if 1≤n then cuspEtaSmallCoeff k (n-1) else 0) -
      (if 2≤n then cuspEtaSmallCoeff k (n-2) else 0)

private theorem cuspEulerFormal_pow_small_coeff (k n : ℕ) (hn : n≤4) :
    (cuspEulerFormal^k).coeff n = (cuspEtaSmallCoeff k n : ℂ) := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,PowerSeries.coeff_one,cuspEtaSmallCoeff]
    split <;> simp
  | succ k ih =>
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := cuspEulerFormal_small_coeff
    rw [pow_succ',PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hi (j : ℕ) :
        (cuspEulerFormal^k).coeff (n-j) = (cuspEtaSmallCoeff k (n-j):ℂ) := ih _ (by omega)
    simp only [hi,cuspEtaSmallCoeff,Int.cast_sub]
    interval_cases n <;>
      norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,h₄] <;>
      ring

theorem cuspCoefficient_first_five :
    cuspCoefficient 1 = 1 ∧ cuspCoefficient 3 = -12 ∧
      cuspCoefficient 5 = 54 ∧ cuspCoefficient 7 = -88 ∧ cuspCoefficient 9 = -99 := by
  have h (k : ℕ) (hk : k≤4) : cuspCoefficient (2*k+1) = (cuspEtaSmallCoeff 12 k:ℂ) :=
    (cuspCoefficient_odd_formal k).trans (cuspEulerFormal_pow_small_coeff 12 k hk)
  have h₀ : cuspEtaSmallCoeff 12 0 = 1 := by decide +kernel
  have h₁ : cuspEtaSmallCoeff 12 1 = -12 := by decide +kernel
  have h₂ : cuspEtaSmallCoeff 12 2 = 54 := by decide +kernel
  have h₃ : cuspEtaSmallCoeff 12 3 = -88 := by decide +kernel
  have h₄ : cuspEtaSmallCoeff 12 4 = -99 := by decide +kernel
  exact ⟨by simpa [h₀] using h 0 (by decide),by simpa [h₁] using h 1 (by decide),
    by simpa [h₂] using h 2 (by decide),by simpa [h₃] using h 3 (by decide),
    by simpa [h₄] using h 4 (by decide)⟩

end
end PersymmetricExtremals.Chains.SineContinuum
