import PersymmetricExtremals.Chains.SineContinuum.SpatialGapModeData

namespace PersymmetricExtremals.Chains.SineContinuum

open Continuum StringMeasure MeasureTheory Real

noncomputable section

private theorem scalarGap_of_near_left_or_right {a b t ε : ℝ}
    (hab : b<a) (hε : 0≤ε)
    (h : t≤b ∨ a≤t ∨ a-t≤ε ∨ t-b≤ε) : a-t≤(a-t)^2/(a-b)+ε := by
  have hd : 0<a-b := sub_pos.mpr hab
  have hquad : 0≤(a-t)^2/(a-b) := div_nonneg (sq_nonneg _) hd.le
  by_cases hb : t≤b
  · have hX : 0≤a-t := sub_nonneg.mpr (hb.trans hab.le)
    have hProd := mul_le_mul_of_nonneg_left (sub_le_sub_left hb a) hX
    have hTerm : a-t≤(a-t)^2/(a-b) := (le_div_iff₀ hd).2 (by nlinarith only [hProd])
    linarith only [hTerm,hε]
  by_cases ha : a≤t
  · linarith only [ha,hquad,hε]
  rcases h with h₁ | h₂ | he | he
  · exact (hb h₁).elim
  · exact (ha h₂).elim
  · linarith only [he,hquad]
  · have hX : 0≤a-t := sub_nonneg.mpr (le_of_not_ge ha)
    have hX' : a-t≤a-b := sub_le_sub_left (le_of_not_ge hb) a
    have hProd := mul_le_mul he hX' hX hε
    have hTerm : (a-t)-(a-t)^2/(a-b) = (t-b)*(a-t)/(a-b) := by
      field_simp [hd.ne']
      ring
    have hLe : (t-b)*(a-t)/(a-b)≤ε := (div_le_iff₀ hd).2 hProd
    linarith only [hTerm,hLe]

private theorem spatialSigmaDistance_le (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    {i : ℕ} (hi : i≤2) : spatialSigmaDistance θ i≤spatialSigmaGap θ := by
  unfold spatialSigmaGap
  interval_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem spatialSigmaGap_nonneg (θ : Measure UnitPoint) [IsProbabilityMeasure θ] : 0≤spatialSigmaGap θ :=
  (abs_nonneg _).trans (spatialSigmaDistance_le θ (by decide : (0:ℕ)≤2))

theorem canonicalBridgeSigma_strict_order {i j : ℕ} (h : i<j) :
    canonicalBridgeSigma (j+1)<canonicalBridgeSigma (i+1) := by
  unfold canonicalBridgeSigma
  exact Real.sqrt_lt_sqrt (canonicalBridgeLevel_pos j).le (canonicalBridgeLevel_strictAnti h)

/-- The three scalar cases used by the Hellinger gap proof, for all sorted
  positive levels, their negatives, and the zero spectral point. -/
theorem spatialGap_signed_levels (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    {i : ℕ} (hi : i≤1) (t : ℝ)
    (ht : t=0 ∨ ∃ j : ℕ, t=sqrt ((bridgeCovarianceData θ).eigenvalue j) ∨
      t= -sqrt ((bridgeCovarianceData θ).eigenvalue j)) :
    canonicalBridgeSigma (i+1)-t ≤ (canonicalBridgeSigma (i+1)-t)^2/
      (canonicalBridgeSigma (i+1)-canonicalBridgeSigma (i+2))+spatialSigmaGap θ := by
  let a := canonicalBridgeSigma (i+1)
  let b := canonicalBridgeSigma (i+2)
  let ε := spatialSigmaGap θ
  have hab : b<a := canonicalBridgeSigma_strict_order (Nat.lt_succ_self i)
  apply scalarGap_of_near_left_or_right hab (spatialSigmaGap_nonneg θ)
  have hb : 0<b := canonicalBridgeSigma_pos (by omega)
  rcases ht with rfl | ⟨j,rfl | rfl⟩
  · exact Or.inl hb.le
  · let σθ (k : ℕ) := sqrt ((bridgeCovarianceData θ).eigenvalue k)
    have hm : Antitone σθ := fun _ _ hk => sqrt_le_sqrt ((bridgeCovarianceData θ).eigenvalue_antitone hk)
    by_cases hj : j ≤ i
    · refine Or.inr (Or.inr (Or.inl ?_))
      have h₁ : |σθ i-a|≤ε := spatialSigmaDistance_le θ (hi.trans (by decide))
      have h₂ : a-σθ i≤ε := by
        have h := neg_le_of_abs_le h₁
        linarith only [h]
      exact (sub_le_sub_left (hm hj) a).trans h₂
    · refine Or.inr (Or.inr (Or.inr ?_))
      have h₁ : |σθ (i+1)-b|≤ε := spatialSigmaDistance_le θ (Nat.succ_le_succ hi)
      exact (sub_le_sub_right (hm (by omega : i+1≤j)) b).trans ((le_abs_self _).trans h₁)
  · exact Or.inl ((neg_nonpos.mpr (sqrt_nonneg _)).trans hb.le)

/-- The separate comparisons outside and inside the two canonical gaps. -/
theorem spatialGap_comparison_cases (θ : Measure UnitPoint) [IsProbabilityMeasure θ]
    {i : ℕ} (hi : i≤1) :
    let a := canonicalBridgeSigma (i+1)
    let b := canonicalBridgeSigma (i+2)
    let ε := spatialSigmaGap θ
    (∀ t : ℝ, t≤b ∨ a≤t → a-t≤(a-t)^2/(a-b)+ε) ∧
    (∀ k : ℕ, ∀ t : ℝ, t = sqrt ((bridgeCovarianceData θ).eigenvalue k) →
      b < t → t < a → (k ≤ i → a - t ≤ ε) ∧
        (i < k → t - b ≤ ε ∧ a - t - ε ≤ (a - t)^2 / (a - b))) := by
  intro a b ε
  have hab : b<a := canonicalBridgeSigma_strict_order (Nat.lt_succ_self i)
  refine ⟨?_,?_⟩
  · intro t ht
    apply scalarGap_of_near_left_or_right hab (spatialSigmaGap_nonneg θ)
    rcases ht with ht | ht
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
  · intro k t ht _ _
    subst t
    let f (j : ℕ) := sqrt ((bridgeCovarianceData θ).eigenvalue j)
    have hm : Antitone f := fun _ _ hj => sqrt_le_sqrt ((bridgeCovarianceData θ).eigenvalue_antitone hj)
    constructor
    · intro hk
      have h₁ : |f i-a|≤ε := spatialSigmaDistance_le θ (hi.trans (by decide))
      have h₂ := neg_le_of_abs_le h₁
      have h₃ : a-f i≤ε := by linarith only [h₂]
      exact (sub_le_sub_left (hm hk) a).trans h₃
    · intro hk
      have h₁ : |f (i+1)-b|≤ε := spatialSigmaDistance_le θ (Nat.succ_le_succ hi)
      refine ⟨(sub_le_sub_right (hm (Nat.succ_le_of_lt hk)) b).trans ((le_abs_self _).trans h₁),?_⟩
      have h₂ := spatialGap_signed_levels θ hi _ (Or.inr ⟨k,Or.inl rfl⟩)
      linarith only [h₂]

end
end PersymmetricExtremals.Chains.SineContinuum
