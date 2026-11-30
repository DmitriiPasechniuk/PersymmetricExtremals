import PersymmetricExtremals.Jacobi.AppendixWeightLogSum

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- The printed distance to the nearer spectral endpoint. -/
def appendixNearIndex (i : Fin (n+1)) : ℕ :=
  min (i.val+1) (appendixFarIndex i)

theorem appendixNearIndex_pos (i : Fin (n+1)) : 0<appendixNearIndex i :=
  lt_min (Nat.succ_pos _) (appendixFarIndex_pos i)

/-- The opposite printed half of the spectrum, with the middle point
assigned to the half containing the first vertex. -/
def appendixOtherHalf (i : Fin (n+1)) : Finset (Fin (n+1)) :=
  (Finset.univ.erase i).filter fun j =>
    (2*(i.val+1)≤n+1 ∧ n+1<2*(j.val+1)) ∨
    (2*(j.val+1)≤n+1 ∧ n+1<2*(i.val+1))

def appendixSameHalf (i : Fin (n+1)) : Finset (Fin (n+1)) :=
  (Finset.univ.erase i) \ appendixOtherHalf i

/-- The logarithm of one factor in the comparison gap product. -/
def appendixGapLog (hβ : -1 < β) (i j : Fin (n+1)) : ℝ :=
  let S := articleNodes β hβ (n+1)
  let S₀ := shiftedNodes hβ n
  log (|S₀.value i-S₀.value j| / |S.value i-S.value j|)

theorem appendix_weight_log_pointwise_near_index (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i j : Fin (n+1), i≠j →
      let κ := (appendixNearIndex i:ℝ)
      let κ' := (appendixNearIndex j:ℝ)
      let d := |(j.val:ℝ)-(i.val:ℝ)|
      let m := min ((i.val:ℝ)+(j.val:ℝ)+2) (2*((n:ℝ)+1)-(i.val:ℝ)-(j.val:ℝ))
      |appendixGapLog hβ i j| ≤ C*(κ⁻¹+κ'⁻¹)/(d*m) := by
  obtain ⟨A,hA,hPoint⟩ := appendix_node_weight_log_pointwise hβ
  refine ⟨A,hA,?_⟩
  intro n i j hij
  dsimp only
  let d := |(j.val:ℝ)-(i.val:ℝ)|
  let m := min ((i.val:ℝ)+(j.val:ℝ)+2) (2*((n:ℝ)+1)-(i.val:ℝ)-(j.val:ℝ))
  have he (u : Fin (n+1)) : (appendixFarIndex u:ℝ)⁻¹≤(appendixNearIndex u:ℝ)⁻¹ := by
    have h : (0:ℝ)<(appendixNearIndex u:ℝ) := by exact_mod_cast appendixNearIndex_pos u
    have h' : (appendixNearIndex u:ℝ)≤(appendixFarIndex u:ℝ) := by
      exact_mod_cast (min_le_right (u.val+1) (appendixFarIndex u))
    simpa only [one_div] using one_div_le_one_div_of_le h h'
  exact (hPoint n i j hij).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (he i) (he j)) hA.le)
    (appendixNodeGapNumerator_pos i j hij).le)

private theorem appendix_opposite_halves_ranges (i j : Fin (n+1)) (hj : j∈appendixOtherHalf i) :
    let k := (n:ℝ)+1
    let R := (appendixFarIndex i:ℝ)
    let Q := (appendixFarIndex j:ℝ)
    (k/2+1≤R ∧ Q<k/2+1) ∨ (k/2+1≤Q ∧ R<k/2+1) := by
  dsimp only
  simp only [appendixFarIndex_real]
  have H := (Finset.mem_filter.mp hj).2
  rcases H with ⟨hL,hR⟩|⟨hL,hR⟩
  · have h₁ : 2*((i.val:ℝ)+1)≤(n:ℝ)+1 := by exact_mod_cast hL
    have h₂ : (n:ℝ)+1<2*((j.val:ℝ)+1) := by exact_mod_cast hR
    exact Or.inl ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · have h₁ : 2*((j.val:ℝ)+1)≤(n:ℝ)+1 := by exact_mod_cast hL
    have h₂ : (n:ℝ)+1<2*((i.val:ℝ)+1) := by exact_mod_cast hR
    exact Or.inr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem appendix_weight_log_other_half_majorant (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i j : Fin (n+1), j∈appendixOtherHalf i →
      let k := (n:ℝ)+1
      let R := (appendixFarIndex i:ℝ)
      let Q := (appendixFarIndex j:ℝ)
      let d := |(j.val:ℝ)-(i.val:ℝ)|
      |appendixGapLog hβ i j| ≤ (C/k^2)*(R⁻¹+Q⁻¹+d⁻¹) := by
  obtain ⟨A,hA,hPoint⟩ := appendix_node_weight_log_pointwise hβ
  refine ⟨16*A,by positivity,?_⟩
  intro n i j hj
  dsimp only
  let k := (n:ℝ)+1
  let R := (appendixFarIndex i:ℝ)
  let Q := (appendixFarIndex j:ℝ)
  let d := |(j.val:ℝ)-(i.val:ℝ)|
  let l := (i.val:ℝ)+(j.val:ℝ)+2
  let m := min l (R+Q)
  have hk : 0<k := by dsimp [k]; positivity
  have hR : 0<R := by change 0<(appendixFarIndex i:ℝ); exact_mod_cast appendixFarIndex_pos i
  have hQ : 0<Q := by change 0<(appendixFarIndex j:ℝ); exact_mod_cast appendixFarIndex_pos j
  have hi : i≠j := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm
  have hd : 0<d := by
    apply abs_pos.mpr
    intro h
    exact hi (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h).symm))
  have hd' : d=|Q-R| := (appendixFarIndex_distance i j).symm
  have hRk : R≤k := by
    dsimp only [R]
    rw [appendixFarIndex_real]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hQk : Q≤k := by
    dsimp only [Q]
    rw [appendixFarIndex_real]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hEq : l=2*(k+1)-(R+Q) := by
    dsimp only [l,R,Q]
    rw [appendixFarIndex_real i,appendixFarIndex_real j]
    dsimp only [k]
    ring
  have H : (k/2+1≤R ∧ Q<k/2+1) ∨ (k/2+1≤Q ∧ R<k/2+1) :=
    appendix_opposite_halves_ranges i j hj
  have hm : k/2≤m := by
    rcases H with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact le_min (by rw [hEq]; linarith only [hRk,hb]) (by linarith only [ha,hQ])
    · exact le_min (by rw [hEq]; linarith only [hQk,hb]) (by linarith only [ha,hR])
  have hmain : |appendixGapLog hβ i j|≤A*(R⁻¹+Q⁻¹)/(d*m) := by
    have h := hPoint n i j hi
    dsimp only at h
    change |appendixGapLog hβ i j|≤A*(R⁻¹+Q⁻¹)/(d*min l (2*k-(i.val:ℝ)-(j.val:ℝ))) at h
    have HH : 2*k-(i.val:ℝ)-(j.val:ℝ)=R+Q := by
      dsimp only [R,Q]
      rw [appendixFarIndex_real i,appendixFarIndex_real j]
      dsimp only [k]
      ring
    rw [HH] at h
    exact h
  by_cases hLow : R≤k/4 ∨ Q≤k/4
  · have hD : k/4≤d := by
      rw [hd']
      rcases hLow with h|h
      · have hAlt : k/2+1≤Q := by
          rcases H with ⟨ha,_⟩|⟨ha,_⟩
          · exfalso; linarith only [ha,h,hk]
          · exact ha
        exact (by linarith only [hAlt,h] : k/4≤Q-R).trans (le_abs_self _)
      · have hAlt : k/2+1≤R := by
          rcases H with ⟨ha,_⟩|⟨ha,_⟩
          · exact ha
          · exfalso; linarith only [ha,h,hk]
        exact (by linarith only [hAlt,h] : k/4≤ -(Q-R)).trans (neg_le_abs _)
    have hdm : k^2/8≤d*m := by
      have ha := mul_le_mul hD hm (by positivity : 0≤k/2) hd.le
      nlinarith only [ha]
    calc
      _ ≤ A*(R⁻¹+Q⁻¹)/(d*m) := hmain
      _ ≤ A*(R⁻¹+Q⁻¹)/(k^2/8) := div_le_div_of_nonneg_left (by positivity) (by positivity) hdm
      _ = (8*A/k^2)*(R⁻¹+Q⁻¹) := by field_simp [hk.ne']
      _ ≤ (16*A/k^2)*(R⁻¹+Q⁻¹) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [hA]) (sq_nonneg _)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hR₁ : k/4≤R := by by_contra hh; exact hLow (Or.inl (lt_of_not_ge hh).le)
  have hQ₁ : k/4≤Q := by by_contra hh; exact hLow (Or.inr (lt_of_not_ge hh).le)
  have hi₁ : R⁻¹≤4/k := by
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le (by positivity : 0<k/4) hR₁
  have hj₁ : Q⁻¹≤4/k := by
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le (by positivity : 0<k/4) hQ₁
  calc
    _ ≤ A*(R⁻¹+Q⁻¹)/(d*m) := hmain
    _ ≤ A*(R⁻¹+Q⁻¹)/(d*(k/2)) := div_le_div_of_nonneg_left
      (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hm hd.le)
    _ ≤ A*(4/k+4/k)/(d*(k/2)) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hi₁ hj₁) hA.le) (by positivity)
    _ = (16*A/k^2)*d⁻¹ := by
      field_simp [hk.ne',hd.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

private theorem appendix_inverse_far_sum (i : Fin (n+1)) :
    (∑ j ∈ Finset.univ.erase i, (appendixFarIndex j:ℝ)⁻¹)≤ indexHarmonic (n+1) := by
  rw [appendixFarIndex_sum i (fun r : ℕ => (r:ℝ)⁻¹)]
  have h : (∑ j ∈ Finset.Ico 1 (n+2), (j:ℝ)⁻¹)=indexHarmonic (n+1) := by
    rw [Finset.sum_Ico_eq_sum_range,indexHarmonic_sum,show n+2-1=n+1 by omega]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [add_comm]
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)

theorem appendix_weight_log_other_half_sum (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let k := (n:ℝ)+1
      let κ := (appendixNearIndex i:ℝ)
      (∑ j ∈ appendixOtherHalf i, |appendixGapLog hβ i j|)≤
        C*(1/(k*κ)+log k/k^2) := by
  obtain ⟨A,hA,hPoint⟩ := appendix_weight_log_other_half_majorant hβ
  refine ⟨4*A,by positivity,?_⟩
  intro n i
  dsimp only
  let I := appendixOtherHalf i
  let k := (n:ℝ)+1
  let K := (appendixNearIndex i:ℝ)
  let R := (appendixFarIndex i:ℝ)
  let f (j : Fin (n+1)) := (appendixFarIndex j:ℝ)⁻¹
  let g (j : Fin (n+1)) := |(j.val:ℝ)-(i.val:ℝ)|⁻¹
  have hk : 0<k := by dsimp [k]; positivity
  have hk₁ : 1≤k := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hK : 0<K := by change 0<(appendixNearIndex i:ℝ); exact_mod_cast appendixNearIndex_pos i
  have hKR : K≤R := by
    change ((min (i.val+1) (appendixFarIndex i):ℕ):ℝ)≤(appendixFarIndex i:ℝ)
    exact_mod_cast min_le_right (i.val+1) (appendixFarIndex i)
  have hRk : R≤k := by
    dsimp only [R]
    rw [appendixFarIndex_real]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hI : I⊆Finset.univ.erase i := by
    intro _ h
    exact (Finset.mem_filter.mp h).1
  have hC : (I.card:ℝ)≤k := by
    have hc := Finset.card_le_univ I
    rw [Fintype.card_fin] at hc
    change (I.card:ℝ)≤(n:ℝ)+1
    exact_mod_cast hc
  have hF : (∑ j ∈ I, f j)≤ indexHarmonic (n+1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by dsimp [f]; positivity)).trans
      (appendix_inverse_far_sum i)
  have hG : (∑ j ∈ I, g j)≤2*indexHarmonic (n+1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by dsimp [g]; positivity)).trans
      (appendix_gap_sum i)
  have hTerm (j : Fin (n+1)) (hj : j∈I) :
      |appendixGapLog hβ i j|≤(A/k^2)*(R⁻¹+f j+g j) := hPoint n i j hj
  have hlog : indexHarmonic (n+1)≤1+log k := by
    simpa only [indexHarmonic,Nat.cast_succ] using harmonic_le_one_add_log (n+1)
  have hR : 0<R := hK.trans_le hKR
  have hInv : 1/(k*R)≤1/(k*K) := one_div_le_one_div_of_le (mul_pos hk hK)
    (mul_le_mul_of_nonneg_left hKR hk.le)
  have hK₂ : 1/k^2≤1/(k*K) := one_div_le_one_div_of_le (mul_pos hk hK)
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_left (hKR.trans hRk) hk.le)
  have hRate : (A/k^2)*(k*R⁻¹+3*indexHarmonic (n+1))≤
      4*A*(1/(k*K)+log k/k^2) := by
    have h₀ : 0≤log k := log_nonneg hk₁
    calc
      _ ≤ (A/k^2)*(k*R⁻¹+3*(1+log k)) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by norm_num))) (by positivity)
      _ = A*(1/(k*R)+3*(1/k^2)+3*(log k/k^2)) := by
        field_simp [hk.ne',hR.ne']
        ring
      _ ≤ A*(1/(k*K)+3*(1/(k*K))+3*(log k/k^2)) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hInv (mul_le_mul_of_nonneg_left hK₂ (by norm_num))) le_rfl) hA.le
      _ ≤ _ := by nlinarith only [mul_nonneg hA.le (div_nonneg h₀ (sq_nonneg k))]
  calc
    _ ≤ ∑ j ∈ I, (A/k^2)*(R⁻¹+f j+g j) := Finset.sum_le_sum hTerm
    _ = (A/k^2)*((I.card:ℝ)*R⁻¹+(∑ j ∈ I, f j)+(∑ j ∈ I, g j)) := by
      rw [← Finset.mul_sum I (fun j => R⁻¹+f j+g j) (A/k^2),
        Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    _ ≤ (A/k^2)*(k*R⁻¹+indexHarmonic (n+1)+2*indexHarmonic (n+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hC (by positivity)) hF) hG) (by positivity)
    _ = (A/k^2)*(k*R⁻¹+3*indexHarmonic (n+1)) := by ring
    _ ≤ _ := hRate

/-- The three same-half pieces used in the printed summation. -/
theorem appendix_weight_log_same_half_partition (hβ : -1 < β) (i : Fin (n+1)) :
    let I := appendixSameHalf i
    let K := appendixNearIndex i
    let F (j : Fin (n+1)) := |appendixGapLog hβ i j|
    (∑ j ∈ I, F j) =
      (∑ j ∈ I.filter (fun j => 2*appendixNearIndex j<K), F j) +
      (∑ j ∈ I.filter (fun j => K≤2*appendixNearIndex j ∧ appendixNearIndex j≤2*K), F j) +
      (∑ j ∈ I.filter (fun j => 2*K<appendixNearIndex j), F j) := by
  dsimp only
  let I := appendixSameHalf i
  let K := appendixNearIndex i
  let A := I.filter (fun j => 2*appendixNearIndex j<K)
  let B := I.filter (fun j => K≤2*appendixNearIndex j ∧ appendixNearIndex j≤2*K)
  let C := I.filter (fun j => 2*K<appendixNearIndex j)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j ha hb
    have hA := (Finset.mem_filter.mp ha).2
    have hB := (Finset.mem_filter.mp hb).2.1
    omega
  have hABC : Disjoint (A.disjUnion B hAB) C := by
    rw [Finset.disjoint_left]
    intro j hab hc
    have hC := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_disjUnion.mp hab with ha|hb
    · have hA := (Finset.mem_filter.mp ha).2
      omega
    · have hB := (Finset.mem_filter.mp hb).2.2
      omega
  have hEq : (A.disjUnion B hAB).disjUnion C hABC = I := by
    ext j
    simp only [A,B,C,Finset.mem_disjUnion,Finset.mem_filter]
    by_cases h : j∈I
    · simp only [h,true_and,iff_true]
      omega
    · simp only [h,false_and,or_self]
  change (∑ j ∈ I, |appendixGapLog hβ i j|) =
    (∑ j ∈ A, |appendixGapLog hβ i j|)+(∑ j ∈ B, |appendixGapLog hβ i j|)+
    (∑ j ∈ C, |appendixGapLog hβ i j|)
  rw [← hEq,Finset.sum_disjUnion,Finset.sum_disjUnion]

end
end PersymmetricExtremals
