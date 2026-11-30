import PersymmetricExtremals.Chains.Continuum.NuclearSeries

/-! Sorting and zero padding preserve the complete trace, including finite rank.
Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory. The needed
form is proved here.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open Set Filter
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {a : ι → ℝ}

/-- The bound `{i | ε ≤ a i}.Finite`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem summable_superlevel_finite (hs : Summable a) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ a i}.Finite := by
  have h := hs.tendsto_cofinite_zero.eventually (eventually_lt_nhds hε)
  simpa only [mem_ofPred_eq, not_lt] using (Filter.eventually_cofinite.mp h)

/-- Existence: `∃ i, i ∉ s ∧ 0 < a i ∧ ∀ j, j ∉ s → a j ≤ a i`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem positive_maximum_outside (hs : Summable a) (s : Finset ι)
    (h : ∃ i, i ∉ s ∧ 0 < a i) :
    ∃ i, i ∉ s ∧ 0 < a i ∧ ∀ j, j ∉ s → a j ≤ a i := by
  classical
  obtain ⟨i,his,hi⟩ := h
  let t : Set ι := {j | a i ≤ a j ∧ j ∉ s}
  have ht : t.Finite := (summable_superlevel_finite hs hi).subset (fun _ h => h.1)
  have htn : t.Nonempty := ⟨i,le_rfl,his⟩
  obtain ⟨j,hjt,hmax⟩ := ht.toFinset.exists_max_image a (by simpa using htn)
  have hjt' : j ∈ t := ht.mem_toFinset.mp hjt
  refine ⟨j,hjt'.2,hi.trans_le hjt'.1,?_⟩
  intro k hks
  by_cases hk : a i ≤ a k
  · exact hmax k (ht.mem_toFinset.mpr ⟨hk,hks⟩)
  · exact (lt_of_not_ge hk).le.trans hjt'.1

/-- Select the greatest remaining positive coefficient; None means exhaustion.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
def spectralNext (hs : Summable a) (s : Finset ι) : Option ι :=
  if h : ∃ i, i ∉ s ∧ 0 < a i then some (positive_maximum_outside hs s h).choose else none

/-- The set of indices selected after `n` steps of the greedy sorting: each step adds the
largest remaining positive coefficient, if any.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
def spectralSelected (hs : Summable a) : ℕ → Finset ι
  | 0 => ∅
  | n+1 => match spectralNext hs (spectralSelected hs n) with
      | none => spectralSelected hs n
      | some i => insert i (spectralSelected hs n)

/-- Nonincreasing eigenvalue listing with zero padding after exhaustion.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
def spectralSorted (hs : Summable a) (n : ℕ) : ℝ :=
  (spectralNext hs (spectralSelected hs n)).elim 0 a

/-- The bound `i ∉ s ∧ 0 < a i ∧ ∀ j, j ∉ s → a j ≤ a i`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralNext_some (hs : Summable a) {s : Finset ι} {i : ι}
    (h : spectralNext hs s = some i) : i ∉ s ∧ 0 < a i ∧ ∀ j, j ∉ s → a j ≤ a i := by
  unfold spectralNext at h
  split_ifs at h with hp
  · have he : (positive_maximum_outside hs s hp).choose = i := Option.some.inj h
    exact he ▸ (positive_maximum_outside hs s hp).choose_spec

/-- The uniform statement `∀ i, i ∉ s → a i ≤ 0`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralNext_none (hs : Summable a) {s : Finset ι} (h : spectralNext hs s = none) :
    ∀ i, i ∉ s → a i ≤ 0 := by
  unfold spectralNext at h
  split_ifs at h with hp
  intro i hi
  exact le_of_not_gt (fun ha => hp ⟨i,hi,ha⟩)

/-- The selected index sets increase with the step.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_mono_step (hs : Summable a) (n : ℕ) :
    spectralSelected hs n ⊆ spectralSelected hs (n+1) := by
  classical
  rw [spectralSelected]
  split <;> simp

/-- Monotonicity in increasing order: `Monotone (spectralSelected hs)`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_mono (hs : Summable a) : Monotone (spectralSelected hs) :=
  monotone_nat_of_le_succ (spectralSelected_mono_step hs)

/-- The bound `(spectralSelected hs n).card ≤ n`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_card_le (hs : Summable a) (n : ℕ) : (spectralSelected hs n).card ≤ n := by
  induction n with
  | zero => simp [spectralSelected]
  | succ n ih =>
    rw [spectralSelected]
    cases h : spectralNext hs (spectralSelected hs n) with
    | none => exact ih.trans (Nat.le_succ n)
    | some i => rw [Finset.card_insert_of_notMem (spectralNext_some hs h).1]; omega

/-- The bound `0 ≤ spectralSorted hs n`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSorted_nonneg (hs : Summable a) (n : ℕ) : 0 ≤ spectralSorted hs n := by
  unfold spectralSorted
  cases h : spectralNext hs (spectralSelected hs n) with
  | none => exact le_rfl
  | some i => exact (spectralNext_some hs h).2.1.le

/-- The identity `spectralSorted hs n = a i`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSorted_eq (hs : Summable a) {n : ℕ} {i : ι}
    (h : spectralNext hs (spectralSelected hs n) = some i) : spectralSorted hs n = a i := by simp only [spectralSorted,h,Option.elim_some]

/-- The bound `a i ≤ spectralSorted hs n`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSorted_max (hs : Summable a) (n : ℕ) {i : ι}
    (hi : i ∉ spectralSelected hs n) : a i ≤ spectralSorted hs n := by
  unfold spectralSorted
  cases h : spectralNext hs (spectralSelected hs n) with
  | none => exact spectralNext_none hs h i hi
  | some j => exact (spectralNext_some hs h).2.2 i hi

/-- Monotonicity in decreasing order: `Antitone (spectralSorted hs)`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSorted_antitone (hs : Summable a) : Antitone (spectralSorted hs) := by
  apply antitone_nat_of_succ_le
  intro n
  cases h : spectralNext hs (spectralSelected hs (n+1)) with
  | none => simpa only [spectralSorted,h,Option.elim_none] using spectralSorted_nonneg hs n
  | some i =>
    rw [spectralSorted_eq hs h]
    apply spectralSorted_max
    exact fun hi => (spectralNext_some hs h).1 (spectralSelected_mono_step hs n hi)

/-- The identity `(∑ i ∈ spectralSelected hs n, a i) = ∑ j ∈ Finset.range n, spectralSorted hs
j`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_sum (hs : Summable a) (n : ℕ) :
    (∑ i ∈ spectralSelected hs n, a i) = ∑ j ∈ Finset.range n, spectralSorted hs j := by
  classical
  induction n with
  | zero => simp [spectralSelected]
  | succ n ih =>
    rw [Finset.sum_range_succ,spectralSelected]
    cases h : spectralNext hs (spectralSelected hs n) with
    | none => simp only [ih,spectralSorted,h,Option.elim_none,add_zero]
    | some i =>
      rw [Finset.sum_insert (spectralNext_some hs h).1,ih,spectralSorted_eq hs h]
      exact add_comm _ _

/-- The uniform statement `∀ j ∈ spectralSelected hs n, a i ≤ a j`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_ge_missing (hs : Summable a) (n : ℕ) {i : ι}
    (hi : i ∉ spectralSelected hs n) : ∀ j ∈ spectralSelected hs n, a i ≤ a j := by
  induction n with
  | zero => simp [spectralSelected]
  | succ n ih =>
    rw [spectralSelected] at hi ⊢
    cases h : spectralNext hs (spectralSelected hs n) with
    | none =>
      simp only [h] at hi
      exact ih hi
    | some k =>
      simp only [h] at hi
      have hin : i ∉ spectralSelected hs n := fun hh => hi (Finset.mem_insert_of_mem hh)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (spectralNext_some hs h).2.2 i hin
      · exact ih hin j hj

/-- The bound `spectralSorted hs n ≤ a i`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_ge_last (hs : Summable a) (hn : ∀ i, 0 ≤ a i) (n : ℕ)
    {i : ι} (hi : i ∈ spectralSelected hs (n+1)) : spectralSorted hs n ≤ a i := by
  cases h : spectralNext hs (spectralSelected hs n) with
  | none => simpa only [spectralSorted,h,Option.elim_none] using hn i
  | some j =>
    rw [spectralSorted_eq hs h]
    rw [spectralSelected,h] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact spectralSelected_ge_missing hs n (spectralNext_some hs h).1 i hi

/-- The identity `(spectralSelected hs n).card = n`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_card_of_missing (hs : Summable a) (n : ℕ) {i : ι}
    (hi : i ∉ spectralSelected hs n) (hp : 0 < a i) : (spectralSelected hs n).card = n := by
  induction n with
  | zero => simp [spectralSelected]
  | succ n ih =>
    have hin : i ∉ spectralSelected hs n := fun hh => hi (spectralSelected_mono_step hs n hh)
    rw [spectralSelected]
    cases h : spectralNext hs (spectralSelected hs n) with
    | none => exact (not_lt_of_ge (spectralNext_none hs h i hin) hp).elim
    | some k => rw [Finset.card_insert_of_notMem (spectralNext_some hs h).1, ih hin]

/-- Every positive coefficient is selected in finite time.

Existence: `∃ n, i ∈ spectralSelected hs n`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_exhausts (hs : Summable a) (hn : ∀ i, 0 ≤ a i) {i : ι} (hp : 0 < a i) :
    ∃ n, i ∈ spectralSelected hs n := by
  by_contra! hi
  obtain ⟨n,hn'⟩ := exists_nat_gt ((∑' j, a j) / a i)
  have hcard := spectralSelected_card_of_missing hs n (hi n) hp
  have hsum : (n : ℝ) * a i ≤ ∑' j, a j := by
    calc
      _ = ∑ j ∈ spectralSelected hs n, a i := by simp [hcard]
      _ ≤ ∑ j ∈ spectralSelected hs n, a j :=
        Finset.sum_le_sum (fun j hj => spectralSelected_ge_missing hs n (hi n) j hj)
      _ ≤ _ := hs.sum_le_tsum _ (fun j _ => hn j)
  exact not_lt_of_ge hsum ((div_lt_iff₀ hp).mp hn')

/-- Summability: `Summable (spectralSorted hs)`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSorted_summable (hs : Summable a) (hn : ∀ i, 0 ≤ a i) :
    Summable (spectralSorted hs) := by
  apply summable_of_sum_range_le (spectralSorted_nonneg hs)
  intro n
  rw [← spectralSelected_sum]
  exact hs.sum_le_tsum _ (fun i _ => hn i)

/-- Existence: `∃ n, ∀ i ∈ s, 0 < a i → i ∈ spectralSelected hs
n`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSelected_contains_finite (hs : Summable a) (hn : ∀ i, 0 ≤ a i) (s : Finset ι) :
    ∃ n, ∀ i ∈ s, 0 < a i → i ∈ spectralSelected hs n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n,hn'⟩ := ih
    by_cases hp : 0 < a i
    · obtain ⟨k,hk⟩ := spectralSelected_exhausts hs hn hp
      refine ⟨max n k, ?_⟩
      intro j hj hjp
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact spectralSelected_mono hs (le_max_right n k) hk
      · exact spectralSelected_mono hs (le_max_left n k) (hn' j hj hjp)
    · refine ⟨n,?_⟩
      intro j hj hjp
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hp hjp).elim
      · exact hn' j hj hjp

/-- Sorting and zero padding preserve the complete trace, including finite rank.

The identity `(∑' n, spectralSorted hs n) = ∑' i, a i`.

Source: Riesz and Sz.-Nagy, Functional Analysis — compact self-adjoint spectral theory.
-/
theorem spectralSorted_tsum (hs : Summable a) (hn : ∀ i, 0 ≤ a i) :
    (∑' n, spectralSorted hs n) = ∑' i, a i := by
  have hsorted := spectralSorted_summable hs hn
  apply le_antisymm
  · apply Real.tsum_le_of_sum_range_le (spectralSorted_nonneg hs)
    intro n
    rw [← spectralSelected_sum]
    exact hs.sum_le_tsum _ (fun i _ => hn i)
  · apply Real.tsum_le_of_sum_le hn
    intro s
    obtain ⟨n,hcover⟩ := spectralSelected_contains_finite hs hn s
    let t := s.filter (fun i => 0 < a i)
    have he : (∑ i ∈ s, a i) = ∑ i ∈ t, a i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hit
      have hp : ¬0 < a i := fun hp => hit (Finset.mem_filter.mpr ⟨hi,hp⟩)
      exact le_antisymm (le_of_not_gt hp) (hn i)
    have ht : t ⊆ spectralSelected hs n := by
      intro i hi
      obtain ⟨his,hip⟩ := Finset.mem_filter.mp hi
      exact hcover i his hip
    rw [he]
    calc
      _ ≤ ∑ i ∈ spectralSelected hs n, a i :=
        Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hn i)
      _ = ∑ j ∈ Finset.range n, spectralSorted hs j := spectralSelected_sum hs n
      _ ≤ _ := hsorted.sum_le_tsum _ (fun j _ => spectralSorted_nonneg hs j)

end
end PersymmetricExtremals.Chains.Continuum
