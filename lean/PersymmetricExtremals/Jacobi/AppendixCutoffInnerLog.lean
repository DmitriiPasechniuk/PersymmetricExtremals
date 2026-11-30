import PersymmetricExtremals.Jacobi.AppendixCutoffLogBounds
import PersymmetricExtremals.Jacobi.AppendixFineNodeError
import PersymmetricExtremals.Jacobi.AppendixNodeWeightLog
import PersymmetricExtremals.Jacobi.AppendixPolynomialGeometry

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

theorem appendix_cutoff_inner_index_bound {β : ℝ} (hβ : -1<β) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ i : Fin (n+1), (1/4:ℝ)≤(shiftedNodes hβ n).value i →
      ((i.val:ℝ)+1)≤(3/4)*((n:ℝ)+1) := by
  let δ := (β+1/2)/2
  let n₀ := max 4 ⌈4*|δ|⌉₊
  refine ⟨n₀,?_⟩
  intro n hn i hi
  let N := (n:ℝ)+1
  let D := shiftedSize β (n+1)
  let φ := modelAngle β i
  let e := epsilon β n
  have hD : 0<D := shiftedSize_pos hβ (Nat.succ_pos n)
  have hN : 0<N := by dsimp only [N]; positivity
  have hN₀ : (4:ℝ)≤n := by exact_mod_cast (le_max_left _ _).trans hn
  have hD₀ : D=N+δ := by dsimp only [D,N,δ,shiftedSize]; push_cast; ring
  have hδ : 4*|δ|≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hD₁ : D≤(5/4)*N := by dsimp only [N] at hD₀ ⊢; linarith only [hD₀,hδ,le_abs_self δ]
  have hI : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hφ₀ : 0≤φ := by dsimp only [φ,modelAngle]; positivity
  have hφπ : φ≤π := by
    change (((i.val:ℝ)+1/2)*π)/D≤π
    apply (div_le_iff₀ hD).mpr
    have he : (i.val:ℝ)+1/2≤D := by
      dsimp only [N,δ] at hD₀
      linarith only [hD₀,hI,hβ]
    exact mul_comm (D) π ▸ mul_le_mul_of_nonneg_right he pi_pos.le
  have ha : (8/9:ℝ)≤1-e := appendix_affine_scale_lower hβ n
  have he : e≤1/9 := by linarith only [ha]
  have hz := appendix_shiftedNodes_value_cos hβ i
  change (shiftedNodes hβ n).value i=(1-e)*cos φ+e at hz
  have hProd : 0<(1-e)*cos φ := by linarith only [hz,hi,he]
  have hc : 0<cos φ := pos_of_mul_pos_right hProd (by linarith only [ha])
  have hMid : φ≤π/2 := by
    by_contra! h
    have H := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0≤π/2) hφπ h
    rw [cos_pi_div_two] at H
    exact (not_lt_of_ge hc.le) H
  have hI₁ : (i.val:ℝ)+1/2≤D/2 := by
    change (((i.val:ℝ)+1/2)*π)/D≤π/2 at hMid
    have H := (div_le_iff₀ hD).mp hMid
    apply le_of_mul_le_mul_right _ pi_pos
    nlinarith only [H]
  change (i.val:ℝ)+1≤(3/4)*N
  dsimp only [N] at hD₁ ⊢
  linarith only [hD₁,hI₁,hN₀]

/-- Logarithmic factor bound for two nodes in the comparison set (A_{1/4}). -/
theorem appendix_cutoff_inner_log_bound {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∀ i j : Fin (n+1), i≠j →
      (1/4:ℝ)≤(shiftedNodes hβ n).value i → (1/4:ℝ)≤(shiftedNodes hβ n).value j →
      let N := (n:ℝ)+1
      let S₀ := shiftedNodes hβ n
      let S := articleNodes β hβ (n+1)
      |appendixNodeDisplacement hβ i-appendixNodeDisplacement hβ j|/|S₀.value i-S₀.value j|≤
        C/(N^3*|(j.val:ℝ)-(i.val:ℝ)|) ∧
      |log (|S₀.value i-S₀.value j|/|S.value i-S.value j|)|≤
        C/(N^3*|(j.val:ℝ)-(i.val:ℝ)|) := by
  obtain ⟨m,hI⟩ := appendix_cutoff_inner_index_bound hβ
  obtain ⟨A,hA,hFine⟩ := appendix_fine_node_error hβ
  obtain ⟨B,_,hB,_,hGap⟩ := appendix_node_gap hβ
  refine ⟨3*A/B,by positivity,m,?_⟩
  intro n hn i j hij hi hj
  let N := (n:ℝ)+1
  let S₀ := shiftedNodes hβ n
  let S := articleNodes β hβ (n+1)
  let d := |(j.val:ℝ)-(i.val:ℝ)|
  let s := (i.val:ℝ)+(j.val:ℝ)+2
  let p := |S₀.value i-S₀.value j|
  let q := |S.value i-S.value j|
  let E (k : Fin (n+1)) := |S.value k-S₀.value k|
  have hN : 0<N := by dsimp only [N]; positivity
  have hs : 0<s := by dsimp only [s]; positivity
  have hd : 0<d := by
    apply abs_pos.mpr
    intro h
    apply hij
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp h).symm
  have hs' : s≤(3/2)*N := by dsimp only [s,N]; linarith only [hI n hn i hi,hI n hn j hj]
  have hM : s/3≤min s (2*N-(i.val:ℝ)-(j.val:ℝ)) := by
    apply le_min
    · linarith only [hs]
    · dsimp only [s] at hs' ⊢
      linarith only [hs']
  have hScale : d*(s/3)/N^2≤appendixNodePairScale i j := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hd.le) (sq_nonneg _)
  have hG : B*(d*(s/3)/N^2)≤min p q := by
    obtain ⟨h₁,_,h₂,_⟩ := hGap n i j hij
    exact (mul_le_mul_of_nonneg_left hScale hB.le).trans (le_min h₂ h₁)
  have hG₀ : 0<B*(d*(s/3)/N^2) := by positivity
  have hE : E i+E j≤A*s/N^5 :=
    (add_le_add (hFine n i hi) (hFine n j hj)).trans_eq (by dsimp only [s,N]; ring)
  have hCommon : (E i+E j)/min p q≤3*A/B/(N^3*d) := by
    calc
      _ ≤ (E i+E j)/(B*(d*(s/3)/N^2)) := div_le_div_of_nonneg_left
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) hG₀ hG
      _ ≤ (A*s/N^5)/(B*(d*(s/3)/N^2)) := div_le_div_of_nonneg_right hE hG₀.le
      _ = _ := by field_simp [hN.ne',hB.ne',hd.ne',hs.ne']
  refine ⟨?_,(S₀.gap_log_ratio_pointwise S hij).trans hCommon⟩
  change |(S.value i-S₀.value i)-(S.value j-S₀.value j)|/p≤_
  calc
    _ ≤ (E i+E j)/p := div_le_div_of_nonneg_right (abs_sub _ _) (S₀.absoluteGap_pos hij).le
    _ ≤ (E i+E j)/min p q := div_le_div_of_nonneg_left (by dsimp only [E]; positivity)
      (hG₀.trans_le hG) (min_le_left _ _)
    _ ≤ _ := hCommon

end
end PersymmetricExtremals
