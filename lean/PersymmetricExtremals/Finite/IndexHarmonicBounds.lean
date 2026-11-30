import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace PersymmetricExtremals.Finite

open Real
noncomputable section

/-- The harmonic sum viewed in the real numbers. -/
def indexHarmonic (n : ℕ) : ℝ := harmonic n

private theorem indexHarmonic_succ (n : ℕ) :
    indexHarmonic (n+1) = indexHarmonic n + ((n:ℝ)+1)⁻¹ := by
  simp only [indexHarmonic,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Rat.cast_one,
    Nat.cast_add,Nat.cast_one]

theorem indexHarmonic_sum (n : ℕ) :
    indexHarmonic n = ∑ j ∈ Finset.range n, ((j:ℝ)+1)⁻¹ := by
  induction n with
  | zero => simp [indexHarmonic]
  | succ n ih => rw [indexHarmonic_succ,Finset.sum_range_succ,ih]

theorem indexHarmonic_nonneg (n : ℕ) : 0≤ indexHarmonic n := by
  rw [indexHarmonic_sum]
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem indexHarmonic_monotone : Monotone indexHarmonic := by
  intro m n h
  rw [indexHarmonic_sum,indexHarmonic_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)

theorem indexHarmonic_log_bound (n : ℕ) :
    indexHarmonic n ≤ (1+(log 2)⁻¹)*log (2+(n:ℝ)) := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hk : log 2 ≤ log (2+(n:ℝ)) := log_le_log (by norm_num) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have h₁ : 1 ≤ (log 2)⁻¹*log (2+(n:ℝ)) := by
    rw [← div_eq_inv_mul]
    exact (one_le_div h₂).mpr hk
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hn : log (n:ℝ) ≤ log (2+(n:ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simpa only [Nat.cast_zero,add_zero,log_zero] using h₂.le
    · exact log_le_log (by exact_mod_cast h) (by linarith)
  calc
    _ ≤ 1+log (n:ℝ) := harmonic_le_one_add_log n
    _ ≤ (log 2)⁻¹*log (2+(n:ℝ))+log (2+(n:ℝ)) := add_le_add h₁ hn
    _ = _ := by ring

private theorem inverse_index_difference_sum (a m : ℕ) :
    (∑ j ∈ Finset.range m, (((j:ℝ)+1)⁻¹-((a:ℝ)+(j:ℝ)+1)⁻¹)) =
      indexHarmonic m+indexHarmonic a-indexHarmonic (a+m) := by
  induction m with
  | zero => simp [indexHarmonic]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,indexHarmonic_succ,show a+(m+1)=a+m+1 by omega,indexHarmonic_succ]
    push_cast
    ring

theorem harmonic_left_gap_sum {k : ℕ} (hk : 0<k) :
    (∑ j ∈ Finset.range (k-1), 1/(((j:ℝ)+1)*((k:ℝ)-((j:ℝ)+1)))) =
      (2*indexHarmonic (k-1))/(k:ℝ) := by
  let N := k-1
  have hN : 0<(k:ℝ) := by exact_mod_cast hk
  have he (j : ℕ) (hj : j ∈ Finset.range N) :
      1/(((j:ℝ)+1)*((k:ℝ)-((j:ℝ)+1))) =
      (((j:ℝ)+1)⁻¹+((k:ℝ)-((j:ℝ)+1))⁻¹)/(k:ℝ) := by
    have hn : (j:ℝ)+1 < k := by
      have hi := Finset.mem_range.mp hj
      exact_mod_cast (show j+1<k by omega)
    field_simp [hN.ne', (sub_pos.mpr hn).ne']
    ring
  have hreflect :
      (∑ j ∈ Finset.range N, ((k:ℝ)-((j:ℝ)+1))⁻¹) = indexHarmonic N := by
    rw [indexHarmonic_sum]
    rw [← Finset.sum_range_reflect (fun j : ℕ => ((j:ℝ)+1)⁻¹) N]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    congr 1
    have heq : (N-1-j)+1=k-(j+1) := by omega
    change (k:ℝ)-((j:ℝ)+1) = ((N-1-j:ℕ):ℝ)+1
    calc
      _ = ((k-(j+1):ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      _ = (((N-1-j)+1:ℕ):ℝ) := by rw [heq]
      _ = _ := by push_cast; ring
  change _ = (2*indexHarmonic N)/(k:ℝ)
  calc
    _ = ∑ j ∈ Finset.range N, (((j:ℝ)+1)⁻¹+((k:ℝ)-((j:ℝ)+1))⁻¹)/(k:ℝ) :=
      Finset.sum_congr rfl he
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,hreflect,← indexHarmonic_sum]
      ring

theorem harmonic_right_gap_sum {k : ℕ} (hk : 0<k) (m : ℕ) :
    (∑ j ∈ Finset.range m, 1/(((k:ℝ)+(j:ℝ)+1)*((j:ℝ)+1))) ≤
      indexHarmonic k/(k:ℝ) := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have he (j : ℕ) :
      1/(((k:ℝ)+(j:ℝ)+1)*((j:ℝ)+1)) =
      (((j:ℝ)+1)⁻¹-((k:ℝ)+(j:ℝ)+1)⁻¹)/(k:ℝ) := by
    have hJ : 0<(j:ℝ)+1 := by positivity
    have hK : 0<(k:ℝ)+(j:ℝ)+1 := by positivity
    field_simp [hk'.ne',hJ.ne',hK.ne']
    ring
  simp_rw [he]
  rw [← Finset.sum_div,inverse_index_difference_sum]
  apply div_le_div_of_nonneg_right _ hk'.le
  have H := indexHarmonic_monotone (show m≤k+m by omega)
  linarith only [H]

private theorem erase_index_interval {k n : ℕ} (hkn : k≤n) :
    ∃ h : Disjoint (Finset.Ico 1 k) (Finset.Ico (k+1) (n+1)),
      (Finset.Ico 1 (n+1)).erase k =
        (Finset.Ico 1 k).disjUnion (Finset.Ico (k+1) (n+1)) h := by
  have hd : Disjoint (Finset.Ico 1 k) (Finset.Ico (k+1) (n+1)) := by
    rw [Finset.disjoint_left]
    intro j ha hb
    have h₁ := (Finset.mem_Ico.mp ha).2
    have h₂ := (Finset.mem_Ico.mp hb).1
    omega
  refine ⟨hd,?_⟩
  ext j
  simp only [Finset.mem_erase,Finset.mem_Ico,Finset.mem_disjUnion]
  omega

theorem indexHarmonic_weighted_gap_sum {k n : ℕ} (hk : 0<k) (hkn : k≤n) :
    (∑ j ∈ (Finset.Ico 1 (n+1)).erase k, 1/((j:ℝ)*|(j:ℝ)-(k:ℝ)|)) ≤
      3*indexHarmonic k/(k:ℝ) := by
  obtain ⟨hd,he⟩ := erase_index_interval hkn
  rw [he,Finset.sum_disjUnion]
  let f (j : ℕ) : ℝ := 1/((j:ℝ)*|(j:ℝ)-(k:ℝ)|)
  have hL :
      (∑ j ∈ Finset.Ico 1 k, f j) = 2*indexHarmonic (k-1)/(k:ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Eq.trans ?_ (harmonic_left_gap_sum hk)
    apply Finset.sum_congr rfl
    intro j hj
    have hJ := Finset.mem_range.mp hj
    have hjk : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1≤k by omega)
    unfold f
    push_cast
    rw [show 1+(j:ℝ)=(j:ℝ)+1 by ring,abs_of_nonpos (sub_nonpos.mpr hjk),neg_sub]
  have hR :
      (∑ j ∈ Finset.Ico (k+1) (n+1), f j) ≤ indexHarmonic k/(k:ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Eq.trans_le ?_ (harmonic_right_gap_sum hk ((n+1)-(k+1)))
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    push_cast
    rw [show (k:ℝ)+1+(j:ℝ)=(k:ℝ)+(j:ℝ)+1 by ring]
    have hJ : 0≤(k:ℝ)+(j:ℝ)+1-(k:ℝ) := by
      have hj : 0≤(j:ℝ) := Nat.cast_nonneg j
      linarith only [hj]
    rw [abs_of_nonneg hJ]
    congr 1
    ring
  change (∑ j ∈ Finset.Ico 1 k, f j)+(∑ j ∈ Finset.Ico (k+1) (n+1), f j) ≤ _
  rw [hL]
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ 2*indexHarmonic (k-1)/(k:ℝ)+indexHarmonic k/(k:ℝ) := add_le_add le_rfl hR
    _ ≤ 2*indexHarmonic k/(k:ℝ)+indexHarmonic k/(k:ℝ) := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (indexHarmonic_monotone (Nat.sub_le ..)) (by norm_num)) hk'.le) le_rfl
    _ = _ := by ring

theorem indexHarmonic_gap_sum {k n : ℕ} (hk : 0<k) (hkn : k≤n) :
    (∑ j ∈ (Finset.Ico 1 (n+1)).erase k, |(j:ℝ)-(k:ℝ)|⁻¹) ≤ 2*indexHarmonic n := by
  obtain ⟨hd,he⟩ := erase_index_interval hkn
  rw [he,Finset.sum_disjUnion]
  let f (j : ℕ) : ℝ := |(j:ℝ)-(k:ℝ)|⁻¹
  have hL : (∑ j ∈ Finset.Ico 1 k, f j)=indexHarmonic (k-1) := by
    rw [Finset.sum_Ico_eq_sum_range,indexHarmonic_sum]
    rw [← Finset.sum_range_reflect (fun j : ℕ => ((j:ℝ)+1)⁻¹) (k-1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hJ := Finset.mem_range.mp hj
    have hjk : 1+(j:ℝ) ≤ k := by
      exact_mod_cast (show 1+j≤k by omega)
    have hI : (k-1-1-j)+1=k-(1+j) := by omega
    unfold f
    push_cast
    rw [abs_of_nonpos (sub_nonpos.mpr hjk),neg_sub]
    congr 1
    calc
      _ = ((k-(1+j):ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      _ = (((k-1-1-j)+1:ℕ):ℝ) := by rw [hI]
      _ = _ := by push_cast; ring
  have hR : (∑ j ∈ Finset.Ico (k+1) (n+1), f j)=indexHarmonic (n-k) := by
    rw [Finset.sum_Ico_eq_sum_range,show n+1-(k+1)=n-k by omega,indexHarmonic_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    push_cast
    rw [show (k:ℝ)+1+(j:ℝ)-(k:ℝ)=(j:ℝ)+1 by ring,abs_of_nonneg (by positivity)]
  change (∑ j ∈ Finset.Ico 1 k, f j)+(∑ j ∈ Finset.Ico (k+1) (n+1), f j) ≤ _
  rw [hL,hR]
  calc
    _ ≤ indexHarmonic n+indexHarmonic n := add_le_add
      (indexHarmonic_monotone (by omega)) (indexHarmonic_monotone (Nat.sub_le ..))
    _ = _ := by ring

/-- Dividing a harmonic sum by the square of its length is decreasing
on the positive natural numbers. -/
theorem indexHarmonic_square_scale {k n : ℕ} (hk : 0<k) (hkn : k≤n) :
    indexHarmonic n/(n:ℝ)^2 ≤ indexHarmonic k/(k:ℝ)^2 := by
  have hs (m : ℕ) (hm : 0<m) :
      indexHarmonic (m+1)/((m:ℝ)+1) ≤ indexHarmonic m/(m:ℝ) := by
    have hm' : 0<(m:ℝ) := by exact_mod_cast hm
    have hM : 1≤ indexHarmonic m := by
      have H := indexHarmonic_monotone (show 1≤m from hm)
      rw [show indexHarmonic 1=1 by norm_num [indexHarmonic,harmonic_succ]] at H
      exact H
    apply (div_le_div_iff₀ (by positivity) hm').mpr
    rw [indexHarmonic_succ]
    have hR : (m:ℝ)*((m:ℝ)+1)⁻¹≤1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
    nlinarith only [hR,hM]
  have hR : indexHarmonic n/(n:ℝ) ≤ indexHarmonic k/(k:ℝ) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkn
    induction d with
    | zero => simp
    | succ d ih =>
      have H := hs (k+d) (by omega)
      have hstep : indexHarmonic (k+(d+1))/((k+(d+1):ℕ):ℝ) ≤
          indexHarmonic (k+d)/((k+d:ℕ):ℝ) := by
        simpa only [Nat.cast_add,Nat.cast_one,Nat.add_assoc,add_assoc] using H
      exact hstep.trans (ih (by omega))
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hn' : 0<(n:ℝ) := by exact_mod_cast hk.trans_le hkn
  have hInv : 1/(n:ℝ)≤1/(k:ℝ) := one_div_le_one_div_of_le hk' (by exact_mod_cast hkn)
  have h := mul_le_mul hR hInv (by positivity : 0≤1/(n:ℝ))
    (div_nonneg (indexHarmonic_nonneg k) hk'.le)
  simpa only [div_eq_mul_inv,one_mul,pow_two,mul_assoc,mul_inv_rev] using h

end
end PersymmetricExtremals.Finite
