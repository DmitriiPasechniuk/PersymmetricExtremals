import PersymmetricExtremals.Chains.Continuum.SpectralSorting
import Mathlib.Order.Interval.Finset.Fin

namespace PersymmetricExtremals.Chains.Continuum

open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem selectedCard_of_next {ι : Type*} {a : ι → ℝ} (hs : Summable a) (n : ℕ)
    {i : ι} (he : spectralNext hs (spectralSelected hs n)=some i) :
    (spectralSelected hs (n+1)).card=n+1 := by
  have h := spectralNext_some hs he
  have hc := spectralSelected_card_of_missing hs n h.1 h.2.1
  rw [spectralSelected,he,Finset.card_insert_of_notMem h.1,hc]

/-- A finite positive decreasing sequence is in sorted order,
  with multiplicities included and a zero tail. -/
theorem spectralSorted_fin_antitone {N : ℕ} {a : Fin N → ℝ} (ha : Antitone a)
    (hp : ∀ i, 0<a i) (hs : Summable a) (n : ℕ) :
    spectralSorted hs n = if h : n<N then a ⟨n,h⟩ else 0 := by
  by_cases hn : n<N
  · rw [dite_eq_left hn]
    let k : Fin N := ⟨n,hn⟩
    refine le_antisymm ?_ ?_
    · by_contra! h
      have hS : spectralSelected hs (n+1) ⊆ Finset.Iio k := by
        intro i hi
        rw [Finset.mem_Iio]
        by_contra! hik
        have h₁ := spectralSelected_ge_last hs (fun j => (hp j).le) n hi
        exact h.not_ge (h₁.trans (ha hik))
      have hcard := Finset.card_le_card hS
      rw [Fin.card_Iio] at hcard
      cases he : spectralNext hs (spectralSelected hs n) with
      | none =>
        simp only [spectralSorted,he,Option.elim_none] at h
        exact (not_lt_of_ge (hp k).le) h
      | some j =>
        rw [selectedCard_of_next hs n he] at hcard
        change n+1≤n at hcard
        omega
    · have hMissing : ∃ i ∈ Finset.Iic k,i∉spectralSelected hs n := by
        by_contra! h
        have hc := (Finset.card_le_card h).trans (spectralSelected_card_le hs n)
        rw [Fin.card_Iic] at hc
        change n+1≤n at hc
        omega
      obtain ⟨i,hi,him⟩ := hMissing
      exact (ha (Finset.mem_Iic.mp hi)).trans (spectralSorted_max hs n him)
  · rw [dite_eq_right hn]
    cases he : spectralNext hs (spectralSelected hs n) with
    | none => simp [spectralSorted,he]
    | some i =>
      have h := Finset.card_le_univ (s := spectralSelected hs (n+1))
      rw [selectedCard_of_next hs n he,Fintype.card_fin] at h
      omega

end
end PersymmetricExtremals.Chains.Continuum
