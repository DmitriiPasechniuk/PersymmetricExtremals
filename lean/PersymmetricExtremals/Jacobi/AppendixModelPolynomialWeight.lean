import PersymmetricExtremals.Jacobi.AppendixPolynomialGeometry
import PersymmetricExtremals.Jacobi.AppendixCanonicalWeightEstimate

namespace PersymmetricExtremals

open Real Finite.CosineModel
noncomputable section

def appendixOrientedExponent (β : ℝ) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  if appendixNearHalf i then 1/2 else betaRight β

def appendixPolynomialWeight {β : ℝ} (hβ : -1<β) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  (Finite.spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val i

/-- The square root of the scaled model weight removes the local endpoint power. -/
theorem appendix_polynomial_weight_profile {β : ℝ} (hβ : -1<β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := (appendixPairEdgeIndex i:ℝ)/((n:ℝ)+1)
      let γ := appendixOrientedExponent β i
      let W := sqrt (((n:ℝ)+1)*appendixPolynomialWeight hβ i)
      c*t^γ≤W ∧ W≤C*t^γ := by
  obtain ⟨a,b,ha,hb,hWeight⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  let δ := min ((1/2:ℝ)^(2*betaRight β)) (1/2)
  have hδ : 0<δ := lt_min (rpow_pos_of_pos (by norm_num) _) (by norm_num)
  refine ⟨sqrt (a*δ),sqrt b,sqrt_pos_of_pos (mul_pos ha hδ),sqrt_pos_of_pos hb,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let L := ((i.val:ℝ)+1)/N
  let R := (appendixFarIndex i:ℝ)/N
  let t := (appendixPairEdgeIndex i:ℝ)/N
  let γ := appendixOrientedExponent β i
  let d := betaRight β
  let w := appendixPolynomialWeight hβ i
  have hd : 0<d := betaRight_pos hβ
  have hN : 0<N := by dsimp only [N]; positivity
  have ht : 0<t := by
    have H : (0:ℝ)<(appendixPairEdgeIndex i:ℝ) := by exact_mod_cast appendixPairEdgeIndex_pos i
    exact div_pos H hN
  have hL : 0≤L := by dsimp only [L]; positivity
  have hR : 0≤R := by dsimp only [R]; positivity
  have hL₁ : L≤1 := (div_le_one hN).mpr (by
    dsimp only [N]
    have H : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith only [H])
  have hR₁ : R≤1 := (div_le_one hN).mpr (by
    dsimp only [N]
    exact_mod_cast Nat.sub_le (n+1) i.val)
  have hSum : L+R=1+1/N := by
    dsimp only [L,R,N,appendixFarIndex]
    rw [Nat.cast_sub i.isLt.le]
    push_cast
    change ((i.val:ℝ)+1)/N+(N-i.val)/N=1+1/N
    field_simp [hN.ne']
    dsimp only [N]
    ring
  have hE : β+3/2=2*d := by dsimp only [d,betaRight]; ring
  have hSplit : δ*t^(2*γ)≤L*R^(2*d) ∧ L*R^(2*d)≤t^(2*γ) := by
    by_cases hi : appendixNearHalf i
    · have hT : t=L := by dsimp only [t,L]; rw [appendixPairEdgeIndex_of_near hi,Nat.cast_succ]
      have hG : γ=1/2 := ite_eq_left hi
      have hL₂ : L≤1/2 := by
        change ((i.val:ℝ)+1)/N≤1/2
        apply (div_le_iff₀ hN).mpr
        have H : 2*((i.val:ℝ)+1)≤N := by
          dsimp only [appendixNearHalf] at hi
          dsimp only [N]
          exact_mod_cast hi
        linarith only [H]
      have hR₂ : 1/2≤R := by linarith only [hL₂,hSum,div_pos zero_lt_one hN]
      have hLo : δ≤R^(2*d) := (min_le_left _ _).trans (rpow_le_rpow (by norm_num) hR₂ (by positivity))
      have hUp : R^(2*d)≤1 := rpow_le_one hR hR₁ (by positivity)
      rw [hT,hG,show (2:ℝ)*(1/2)=1 by norm_num,rpow_one]
      exact ⟨(mul_comm δ L).le.trans (mul_le_mul_of_nonneg_left hLo hL),
        (mul_le_mul_of_nonneg_left hUp hL).trans_eq (mul_one L)⟩
    · have hT : t=R := by dsimp only [t,R]; rw [appendixPairEdgeIndex_of_far hi]
      have hG : γ=d := ite_eq_right hi
      have hL₂ : 1/2≤L := by
        change 1/2≤((i.val:ℝ)+1)/N
        apply (le_div_iff₀ hN).mpr
        have H : N<2*((i.val:ℝ)+1) := by
          unfold appendixNearHalf at hi
          have hh' : n+1<2*(i.val+1) := lt_of_not_ge hi
          dsimp only [N]
          exact_mod_cast hh'
        linarith only [H]
      rw [hT,hG]
      exact ⟨mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hL₂) (rpow_nonneg hR _),
        (mul_le_mul_of_nonneg_right hL₁ (rpow_nonneg hR _)).trans_eq (one_mul _)⟩
  obtain ⟨hLo,hUp,_,_⟩ := hWeight n i
  have hForm : N*appendixNodeWeightProfile β n i=L*R^(2*d) := by
    change N*(1/N*L*R^(β+3/2))=_
    rw [hE]
    field_simp [hN.ne']
  have hLower : (a*δ)*t^(2*γ)≤N*w := by
    calc
      _ = a*(δ*t^(2*γ)) := by ring
      _ ≤ a*(L*R^(2*d)) := mul_le_mul_of_nonneg_left hSplit.1 ha.le
      _ = N*(a*appendixNodeWeightProfile β n i) := by rw [← hForm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLo hN.le
  have hUpper : N*w≤b*t^(2*γ) := by
    calc
      _ ≤ N*(b*appendixNodeWeightProfile β n i) := mul_le_mul_of_nonneg_left hUp hN.le
      _ = b*(L*R^(2*d)) := by rw [← hForm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSplit.2 hb.le
  have hSqrt : sqrt (t^(2*γ))=t^γ := by
    rw [sqrt_eq_rpow,← rpow_mul ht.le,show 2*γ*(1/2)=γ by ring]
  change sqrt (a*δ)*t^γ≤sqrt (N*w) ∧ sqrt (N*w)≤sqrt b*t^γ
  constructor
  · have H := sqrt_le_sqrt hLower
    rwa [sqrt_mul (mul_nonneg ha.le hδ.le),hSqrt] at H
  · have H := sqrt_le_sqrt hUpper
    rwa [sqrt_mul hb.le,hSqrt] at H

end
end PersymmetricExtremals
