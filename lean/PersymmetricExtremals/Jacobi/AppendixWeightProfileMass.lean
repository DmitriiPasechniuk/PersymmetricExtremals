import PersymmetricExtremals.Jacobi.AppendixNodeWeightSums
import PersymmetricExtremals.Jacobi.AppendixJacobiDerivativeRates

namespace PersymmetricExtremals

open Real Set
noncomputable section

variable {β : ℝ}

private theorem sum_rank (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j:ℝ)+1)) = (m:ℝ)*((m:ℝ)+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

/-- Uniform positive total mass of the printed spectral weight envelope. -/
theorem appendix_weight_profile_mass (hβ : -1 < β) :
    ∃ a > (0:ℝ), ∀ n : ℕ,
      a≤(∑ i : Fin (n+1), appendixNodeWeightProfile β n i) ∧
      (∑ i : Fin (n+1), appendixNodeWeightProfile β n i)≤1 := by
  let q := β+3/2
  let a := (1/2:ℝ)^q/18
  have hq : 0≤q := by dsimp [q]; linarith only [hβ]
  have ha : 0<a := by dsimp only [a]; positivity
  refine ⟨a,ha,?_⟩
  intro n
  let k := (n:ℝ)+1
  let l := n+1
  let f (j : ℕ) : ℝ :=
    (1/k)*(((j:ℝ)+1)/k)*(((k-(j:ℝ))/k)^q)
  have hk : 0<k := by dsimp [k]; positivity
  have hNat (j : ℕ) (hj : j∈Finset.range l) : (j:ℝ)+1≤k := by
    change (j:ℝ)+1≤(n:ℝ)+1
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hF (j : ℕ) (hj : j∈Finset.range l) : 0≤f j := by
    have hj' := hNat j hj
    have hR : 0≤k-(j:ℝ) := by linarith only [hj']
    dsimp only [f]
    positivity
  have he : (∑ i : Fin (n+1), appendixNodeWeightProfile β n i) = ∑ j ∈ Finset.range l, f j := by
    rw [← Fin.sum_univ_eq_sum_range f]
    apply Finset.sum_congr rfl
    intro j _
    simp only [appendixNodeWeightProfile,appendixFarIndex_real,f,q,k]
  have hUp : (∑ j ∈ Finset.range l, f j)≤1 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range l, 1/k := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := hNat j hj
        have hR₀ : 0≤k-(j:ℝ) := by linarith only [hj']
        have hR₁ : k-(j:ℝ)≤k := sub_le_self _ (Nat.cast_nonneg _)
        have hLeft := (div_le_one hk).mpr hj'
        have hRight : ((k-(j:ℝ))/k)^q≤1 := by
          simpa only [one_rpow] using rpow_le_rpow (div_nonneg hR₀ hk.le)
            ((div_le_one hk).mpr hR₁) hq
        change (1/k)*(((j:ℝ)+1)/k)*((k-(j:ℝ))/k)^q≤1/k
        calc
          _ ≤ ((1/k)*1)*1 := mul_le_mul
            (mul_le_mul_of_nonneg_left hLeft (by positivity)) hRight (by positivity) (by positivity)
          _ = _ := by rw [mul_one,mul_one]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,show (l:ℝ)=k from Nat.cast_succ n]
        field_simp [hk.ne']
  refine ⟨?_,he.trans_le hUp⟩
  by_cases h₀ : n=0
  · subst n
    have hA : a≤1 := by
      have h : (1/2:ℝ)^q≤1 := by
        simpa only [one_rpow] using rpow_le_rpow (by norm_num : (0:ℝ)≤1/2)
          (by norm_num : (1/2:ℝ)≤1) hq
      dsimp only [a]
      linarith only [h]
    have hM : (∑ i : Fin (0+1), appendixNodeWeightProfile β 0 i)=1 := by
      simp [appendixNodeWeightProfile,appendixFarIndex]
    rw [hM]
    exact hA
  let m := l/2
  have h₁ : 2≤l := by dsimp [l]; omega
  have hm : m≤l := Nat.div_le_self _ _
  have hm₃ : l≤3*m := by dsimp only [m]; omega
  have hm₂ : 2*m≤l := by dsimp only [m]; omega
  have hmf : (2:ℝ)*(m:ℝ)≤k := by
    change (2:ℝ)*(m:ℝ)≤(n:ℝ)+1
    exact_mod_cast hm₂
  have hmf' : k≤3*(m:ℝ) := by
    change (n:ℝ)+1≤3*(m:ℝ)
    exact_mod_cast hm₃
  have hb : (∑ j ∈ Finset.range m, ((j:ℝ)+1))≥k^2/18 := by
    rw [sum_rank]
    have h := pow_le_pow_left₀ hk.le hmf' 2
    nlinarith only [h,Nat.cast_nonneg (α:=ℝ) m]
  rw [he]
  calc
    _ = (((1/2:ℝ)^q)/k^2)*(k^2/18) := by
      dsimp only [a]
      field_simp [hk.ne']
    _ ≤ (((1/2:ℝ)^q)/k^2)*(∑ j ∈ Finset.range m, ((j:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ∑ j ∈ Finset.range m, (((1/2:ℝ)^q)/k^2)*((j:ℝ)+1) := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range m, f j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : (j:ℝ)≤m := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hR : (1/2:ℝ)≤(k-(j:ℝ))/k := (le_div_iff₀ hk).mpr (by linarith only [hmf,hj'])
      have hRp := rpow_le_rpow (by norm_num : (0:ℝ)≤1/2) hR hq
      change (((1/2:ℝ)^q)/k^2)*((j:ℝ)+1)≤f j
      calc
        _ = ((1/k)*(((j:ℝ)+1)/k))*(1/2:ℝ)^q := by simp only [div_eq_mul_inv,← inv_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRp (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun j hj _ => hF j hj)

end
end PersymmetricExtremals
