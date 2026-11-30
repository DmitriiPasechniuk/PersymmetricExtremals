import PersymmetricExtremals.Finite.CosineBoundaryLink
import PersymmetricExtremals.Finite.CosineCouplingBounds
import PersymmetricExtremals.Finite.CosineDiagonalBounds
import Mathlib.Data.Fintype.Order

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
noncomputable section

variable {γ d : ℝ}

/-- The all-dimension coefficient bounds on the first half of each cosine chain. -/
theorem cosine_uniform_coefficients (hγ : 0<γ) (hd : 0<d) :
    ∃ K > (0:ℝ), ∀ n : ℕ, ∀ j : Fin n,
      let m := (j.val:ℝ)+1
      let J := model n γ d hγ hd
      let a := J.matrix j.castSucc j.succ
      let b := J.matrix j.succ j.succ
      m≤((n:ℝ)+1)/2+2 → K⁻¹≤a ∧ |a-1/2|+|b|≤K/m^2 := by
  obtain ⟨a₀,A₀,ha₀,hA₀,n₀,hFirst⟩ := cosine_first_link_bounds hγ hd
  obtain ⟨a₁,A₁,ha₁,hA₁,n₁,hLink⟩ := cosine_bulk_coupling_bounds hγ hd
  obtain ⟨A₂,hA₂,n₂,hDiag⟩ := cosine_bulk_diagonal_bounds hγ hd
  let N := max (max n₀ n₁) (max n₂ 6)
  let J (n : ℕ) := model n γ d hγ hd
  let a {n : ℕ} (j : Fin n) := (J n).matrix j.castSucc j.succ
  let b {n : ℕ} (j : Fin n) := (J n).matrix j.succ j.succ
  let F (p : Σ n : Fin N, Fin n.val) : ℝ :=
    (a p.2)⁻¹+((p.2.val:ℝ)+1)^2*(|a p.2-1/2|+|b p.2|)
  obtain ⟨D,hD⟩ := _root_.Finite.bddAbove_range F
  let K := 1+|D|+A₀+4*A₁+A₂+a₀⁻¹+a₁⁻¹
  have hi₀ : 0≤a₀⁻¹ := inv_nonneg.mpr ha₀.le
  have hi₁ : 0≤a₁⁻¹ := inv_nonneg.mpr ha₁.le
  have hK : 0<K := by dsimp only [K]; positivity
  have hRecip {c : ℝ} (hc : 0<c) (hck : c⁻¹≤K) : K⁻¹≤c := by
    rw [← one_div] at hck ⊢
    exact (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using (div_le_iff₀ hc).mp hck)
  have hK₀ : K⁻¹≤a₀ := hRecip ha₀ (by dsimp only [K]; linarith only [abs_nonneg D,hA₀,hA₁,hA₂,hi₁])
  have hK₁ : K⁻¹≤a₁ := hRecip ha₁ (by dsimp only [K]; linarith only [abs_nonneg D,hA₀,hA₁,hA₂,hi₀])
  refine ⟨K,hK,?_⟩
  intro n j
  dsimp only
  intro hRange
  let m := (j.val:ℝ)+1
  have hm : 0<m := by dsimp only [m]; positivity
  change K⁻¹≤a j ∧ |a j-1/2|+|b j|≤K/m^2
  by_cases hn : N≤n
  · have h₀ : n₀≤n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have h₁ : n₁≤n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have h₂ : n₂≤n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h6 : 6≤n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have h6' : (6:ℝ)≤n := by exact_mod_cast h6
    have hDiagIndex : j.val+1<n := by
      have hj : j.val+1≤n := j.isLt
      suffices j.val+1≠n by omega
      intro he
      have he' : m=(n:ℝ) := by dsimp only [m]; exact_mod_cast he
      linarith only [he',h6',hRange]
    have hmRange : (j.succ.val:ℝ)≤((n:ℝ)+1)/2+2 := by
      simpa only [Fin.val_succ,Nat.cast_succ] using hRange
    have hb : |b j|≤A₂/m^2 := by
      simpa only [b,J,Fin.val_succ,Nat.cast_succ,m] using
        hDiag n h₂ j.succ (by simp) hDiagIndex hmRange
    have hCoupling : K⁻¹≤a j ∧ |a j-1/2|≤(A₀+4*A₁)/m^2 := by
      by_cases hzero : j.val=0
      · obtain ⟨hl,he⟩ := hFirst n h₀ j hzero
        refine ⟨hK₀.trans hl,he.trans ?_⟩
        dsimp only [m]
        rw [hzero,Nat.cast_zero,zero_add,one_pow,div_one]
        linarith only [hA₁]
      · have hj : 1≤j.val := by omega
        have hj' : (1:ℝ)≤j.val := by exact_mod_cast hj
        have hJRange : (j.val:ℝ)≤((n:ℝ)+1)/2+2 := by linarith only [hRange]
        obtain ⟨hl,he⟩ := hLink n h₁ j hj hJRange
        refine ⟨hK₁.trans hl,he.trans ?_⟩
        have hp : m^2≤4*(j.val:ℝ)^2 := by
          have H := pow_le_pow_left₀ hm.le (show m≤2*(j.val:ℝ) by dsimp only [m]; linarith only [hj']) 2
          nlinarith only [H]
        calc
          _ = 4*A₁/(4*(j.val:ℝ)^2) := by ring
          _ ≤ (4*A₁)/m^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm) hp
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hA₀]) (sq_nonneg _)
    refine ⟨hCoupling.1,(add_le_add hCoupling.2 hb).trans ?_⟩
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by dsimp only [K]; linarith only [abs_nonneg D,hi₀,hi₁]) (sq_nonneg _)
  · let p : Σ n : Fin N, Fin n.val := ⟨⟨n,lt_of_not_ge hn⟩,j⟩
    have hp : F p≤D := hD ⟨p,rfl⟩
    have hDk : D≤K := (le_abs_self _).trans
      (by dsimp only [K]; linarith only [hA₀,hA₁,hA₂,hi₀,hi₁])
    have ha : 0<a j := by
      dsimp only [a,J]
      rw [model_upper hγ hd j]
      exact div_pos (sqrt_pos_of_pos (mul_pos (B_pos hγ hd j.isLt)
        (C_pos hγ hd (Nat.succ_pos _) j.isLt))) (by norm_num)
    have hF : (a j)⁻¹+m^2*(|a j-1/2|+|b j|)≤K := hp.trans hDk
    refine ⟨hRecip ha ?_,?_⟩
    · exact (le_add_of_nonneg_right (by positivity)).trans hF
    · apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
      rw [mul_comm]
      exact (le_add_of_nonneg_left (inv_nonneg.mpr ha.le)).trans hF

end
end PersymmetricExtremals.Finite.CosineModel
