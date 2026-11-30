import PersymmetricExtremals.Chains.StringMeasure.CutFunctional

namespace PersymmetricExtremals.Chains.StringMeasure

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

variable (θ : Measure UnitPoint) [IsProbabilityMeasure θ]

def bridgeQuadraticValue (u : BridgeL2 θ) (h : ℝ) : ℝ :=
  h*⟪u, bridgeInverse θ h u⟫_ℝ

private def bridgeVariationalValue (u : BridgeL2 θ) (h : ℝ) (v : BridgeL2 θ) : ℝ :=
  h*‖u - bridgeIntegralOperator θ v‖^2 + ⟪v, bridgeIntegralOperator θ v⟫_ℝ

/-- The concavity in h comes from minimizing a family affine in h. The
unit resolvent supplies the minimizing vector even when the kernel has a nullspace. -/
private theorem variationalValue_minimum (u : BridgeL2 θ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ v, bridgeQuadraticValue θ u h = bridgeVariationalValue θ u h v ∧
      ∀ t, bridgeQuadraticValue θ u h ≤ bridgeVariationalValue θ u h t := by
  let K := bridgeIntegralOperator θ
  let z := bridgeInverse θ h u
  have hz : z+h • K z = u := bridgeShift_inverse_apply θ hh u
  have hs (a b : BridgeL2 θ) : ⟪K a, b⟫_ℝ = ⟪a, K b⟫_ℝ :=
    (bridgeIntegralOperator_positive θ).1 a b
  have hpos (a : BridgeL2 θ) : 0 ≤ ⟪a, K a⟫_ℝ := by
    rw [real_inner_comm]
    exact (bridgeIntegralOperator_positive θ).2 a
  have hval : bridgeQuadraticValue θ u h = h*‖z‖^2+h*h*⟪z,K z⟫_ℝ := by
    change h*⟪u,z⟫_ℝ = _
    rw [← hz, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hs]
    ring
  have hV (t : BridgeL2 θ) :
      bridgeVariationalValue θ u h (h • z+t) =
        bridgeQuadraticValue θ u h + h*‖K t‖^2 + ⟪t,K t⟫_ℝ := by
    have hres : u - K (h • z+t) = z-K t := by
      rw [← hz, map_add, map_smul]
      abel
    change h*‖u - K (h • z+t)‖^2 + ⟪h • z+t,K (h • z+t)⟫_ℝ = _
    rw [hres, norm_sub_sq_real, map_add, map_smul, inner_add_left]
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have hcross : ⟪t,K z⟫_ℝ = ⟪z,K t⟫_ℝ := by
      rw [← hs z t, real_inner_comm]
    rw [hcross,hval]
    ring
  refine ⟨h • z, ?_, ?_⟩
  · simpa only [add_zero, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_left]
      using (hV 0).symm
  · intro t
    have he : h • z + (t - h • z) = t := by abel
    rw [← he, hV]
    exact (le_add_of_nonneg_right (mul_nonneg hh (sq_nonneg _))).trans
      (le_add_of_nonneg_right (hpos _))

theorem bridgeQuadraticValue_at_zero (u : BridgeL2 θ) : bridgeQuadraticValue θ u 0 = 0 := by
  simp [bridgeQuadraticValue]

theorem bridgeQuadraticValue_monotone (u : BridgeL2 θ) :
    MonotoneOn (bridgeQuadraticValue θ u) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨v,hv,_⟩ := variationalValue_minimum θ u hb
  obtain ⟨_,_,h⟩ := variationalValue_minimum θ u ha
  rw [hv]
  apply (h v).trans
  unfold bridgeVariationalValue
  exact add_le_add_left (mul_le_mul_of_nonneg_right hab (sq_nonneg _)) _

theorem bridgeQuadraticValue_concave (u : BridgeL2 θ) :
    ConcaveOn ℝ (Ici 0) (bridgeQuadraticValue θ u) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hh : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  obtain ⟨v,hv,_⟩ := variationalValue_minimum θ u hh
  obtain ⟨_,_,h₁⟩ := variationalValue_minimum θ u hx
  obtain ⟨_,_,h₂⟩ := variationalValue_minimum θ u hy
  change a*bridgeQuadraticValue θ u x+b*bridgeQuadraticValue θ u y ≤
    bridgeQuadraticValue θ u (a*x+b*y)
  rw [hv]
  calc
    _ ≤ a*bridgeVariationalValue θ u x v+b*bridgeVariationalValue θ u y v :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁ v) ha) (mul_le_mul_of_nonneg_left (h₂ v) hb)
    _ = _ := by
      unfold bridgeVariationalValue
      rw [show b = 1-a by linarith]
      ring

theorem bridgeDiagonal_compare {h : ℝ} (hh : 0 ≤ h) (p : UnitPoint) :
    min 1 (4*h) * bridgeDiagonal θ (1/4) p ≤ bridgeDiagonal θ h p := by
  let u := bridgeCut θ p
  change min 1 (4*h) * (1+bridgeQuadraticValue θ u (1/4)) ≤
    1+bridgeQuadraticValue θ u h
  by_cases hq : h ≤ 1/4
  · have h01 : (0 : ℝ) ∈ Ici 0 := show (0 : ℝ) ≤ 0 from le_rfl
    have hq1 : (1/4 : ℝ) ∈ Ici 0 := by norm_num
    have hmax : 4*h ≤ 1 := by linarith
    have hconc := (bridgeQuadraticValue_concave θ u).2 hq1 h01
      (show 0 ≤ 4*h by positivity) (sub_nonneg.mpr hmax) (show 4*h+(1-4*h)=1 by ring)
    simp only [smul_eq_mul, bridgeQuadraticValue_at_zero, mul_zero, add_zero] at hconc
    rw [show 4*h*(1/4)=h by ring] at hconc
    rw [min_eq_right hmax]
    linarith
  · have hmono := (bridgeQuadraticValue_monotone θ u) (by norm_num : (1/4 : ℝ) ∈ Ici 0)
      (show h ∈ Ici 0 from hh) (le_of_not_ge hq)
    rw [min_eq_left (by linarith [le_of_not_ge hq]), one_mul]
    linarith


theorem measureEnergy_compare {h : ℝ} (hh : 0 ≤ h) :
    ENNReal.ofReal ((min 1 (4*h))^2) * measureEnergy θ (1/4) ≤ measureEnergy θ h := by
  let c : ℝ := min 1 (4*h)
  have hc : 0 ≤ c := le_min zero_le_one (by positivity)
  unfold measureEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro p
  have h₀ := bridgeDiagonal_ge_one θ (by norm_num : (0 : ℝ) ≤ 1/4) p
  have h₁ := bridgeDiagonal_compare θ hh p
  have hs := pow_le_pow_left₀ (mul_nonneg hc (zero_le_one.trans h₀)) h₁ 2
  have hw := (bridgeWeight_pos p.property).le
  let d := ENNReal.ofReal (Real.sqrt (((θ.map Subtype.val).rnDeriv volume p).toReal))
  change ENNReal.ofReal (c^2) * (ENNReal.ofReal (bridgeWeight p*(bridgeDiagonal θ (1/4) p)^2)/d) ≤
    ENNReal.ofReal (bridgeWeight p*(bridgeDiagonal θ h p)^2)/d
  simp only [div_eq_mul_inv, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  have hn : c^2 * (bridgeWeight p*(bridgeDiagonal θ (1/4) p)^2) ≤
      bridgeWeight p*(bridgeDiagonal θ h p)^2 := by
    calc
      _ = bridgeWeight p*(c*bridgeDiagonal θ (1/4) p)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hw
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hn) le_rfl

end
end PersymmetricExtremals.Chains.StringMeasure
