import PersymmetricExtremals.Finite.CosineLegendreGroundResidual
import PersymmetricExtremals.Finite.CosineLegendreCellMass
import PersymmetricExtremals.Finite.CosineLegendreDiagonalProof
import PersymmetricExtremals.Finite.CosineLegendreEndpointSum

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ}

theorem legendreGroundResidual_sum (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ i : Fin (n+1),
      let h := legendreStep β n
      let v := legendreShift β
      let t := legendreNode β n i
      let ℓ := legendreLog t
      t ≤ π/2 →
      (2*sin (v*h))*(∑ m : Fin (n+1), |legendreSample β n i m| *|legendreGroundResidual hβ i m|) ≤
        C*h^3*ℓ*log ((n:ℝ)+1) := by
  obtain ⟨A,hA,hA'⟩ := legendreGroundResidual_endpoints hβ
  obtain ⟨B,hB,hB'⟩ := kernel_abs_uniform_from_source_left
  obtain ⟨D,hD,hD'⟩ := legendre_diagonal_cell_sum hβ
  obtain ⟨F,hF,hF'⟩ := legendreLog_node_bound hβ
  let v := legendreShift β
  let C := 2*D+2*B/log 2+4*v*A*B^2*F
  have hv := legendreShift_pos hβ
  have hlog₂ := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn i
  dsimp only
  intro hi
  let h := legendreStep β n
  let t := legendreNode β n i
  let ℓ := legendreLog t
  let s₀ := sin (v*h)
  let ψ := legendreSample β n i
  let r := legendreGroundResidual hβ i
  let U (m : Fin (n+1)) := |ψ m| *(|ψ m|+legendreCellSecondMax β n i m)
  let V := (2*v*A*B^2)*h^3*ℓ^2
  let T := log ((n:ℝ)+1)
  let I := legendreInteriorVertices n
  have hh := legendreStep_pos hβ n
  have ht := legendreNode_mem hβ i
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (legendreLog_ge_one ht.1 ht.2.le)
  have hk (m : Fin (n+1)) : |ψ m| ≤ B*ℓ := by
    have hm := legendreNode_mem hβ m
    exact hB' t ⟨ht.1,hi⟩ _ ⟨hm.1.le,hm.2.le⟩
  have hmax (m : Fin (n+1)) : legendreCellAbsMax β n i m ≤ B*ℓ := by
    obtain ⟨s,hs,e⟩ := (legendreCellAbsMax_spec hβ i m).1
    rw [e]
    have he := legendreBoundary_outerBounds hβ m
    exact hB' t ⟨ht.1,hi⟩ s ⟨he.1.trans hs.1,hs.2.trans he.2⟩
  have hs : 0 < s₀ := by
    have H := legendreNode_mem hβ (0 : Fin (n+1))
    rw [show legendreNode β n (0 : Fin (n+1)) = v*h by simp [legendreNode,v,h]] at H
    exact sin_pos_of_pos_of_lt_pi H.1 H.2
  have hs' : s₀ ≤ v*h := sin_le (mul_nonneg hv.le hh.le)
  have hT : log 2 ≤ T := log_le_log (by norm_num) (by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hn'])
  have hT' : 0 ≤ T := hlog₂.le.trans hT
  have hFl : ℓ ≤ F*T := hF' n hn i
  have hmI (m : Fin (n+1)) : m ∈ I ↔ ¬(m=0 ∨ m=Fin.last n) := by
    rw [legendreInteriorVertices_mem]
    have h₀ : m.val≠0 ↔ m≠0 := by simp
    have h₁ : m.val≠n ↔ m≠Fin.last n := by
      constructor
      · intro ha he
        exact ha (congrArg Fin.val he)
      · intro ha he
        exact ha (Fin.ext (by simpa only [Fin.val_last] using he))
    have hn := m.isLt
    push Not
    omega
  have hpart (m : Fin (n+1)) :
      (2*s₀)*(|ψ m| *|r m|) ≤
        (2*h^4)*(if m∈I then U m else 0)+(2*h^3)*(if m=i then |ψ m| else 0)+
          (if m=0 ∨ m=Fin.last n then V else 0) := by
    let d : ℝ := if m=i then 1 else 0
    have hδ : 0 ≤ (if m=i then |ψ m| else 0) := by split <;> positivity
    by_cases hm : m=0 ∨ m=Fin.last n
    · rw [ite_eq_right (fun H => ((hmI m).mp H) hm),ite_eq_left hm,mul_zero,zero_add]
      have hr : |r m| ≤ A*h^2*(B*ℓ) := (hA' n hn i m hm).trans
        (mul_le_mul_of_nonneg_left (hmax m) (by positivity))
      have hmul : |ψ m| *|r m| ≤ (B*ℓ)*(A*h^2*(B*ℓ)) :=
        mul_le_mul (hk m) hr (abs_nonneg _) (by positivity)
      have H : (2*s₀)*(|ψ m| *|r m|) ≤ V := by
        calc
          _ ≤ (2*(v*h))*((B*ℓ)*(A*h^2*(B*ℓ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hmul
              (by positivity) (by positivity)
          _ = _ := by dsimp only [V]; ring
      exact H.trans (le_add_of_nonneg_left (by positivity))
    · have hI := (hmI m).mpr hm
      obtain ⟨hm₀,hmₙ⟩ := (legendreInteriorVertices_mem m).mp hI
      rw [ite_eq_left hI,ite_eq_right hm,add_zero]
      have hi' := legendreGroundResidual_interior hβ i m hm₀ hmₙ
      change s₀*|r m| ≤ h^4*(|ψ m|+legendreCellSecondMax β n i m)+h^3*d at hi'
      calc
        _ = (2*|ψ m|)*(s₀*|r m|) := by ring
        _ ≤ (2*|ψ m|)*(h^4*(|ψ m|+legendreCellSecondMax β n i m)+h^3*d) :=
          mul_le_mul_of_nonneg_left hi' (by positivity)
        _ = _ := by
          by_cases he : m=i
          · simp only [d,ite_eq_left he,U]
            ring
          · simp only [d,ite_eq_right he,U]
            ring
  have hU : (∑ m : Fin (n+1), if m∈I then U m else 0) = ∑ m ∈ I, U m := by
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp
  have hD₁ : (2*h^4)*(∑ m ∈ I, U m) ≤ (2*D)*h^3*ℓ*T := by
    have H := hD' n i hi
    change h^3*(∑ m ∈ I, U m) ≤ D*ℓ*h^2*T at H
    calc
      _ = (2*h)*(h^3*(∑ m ∈ I, U m)) := by ring
      _ ≤ (2*h)*(D*ℓ*h^2*T) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by ring
  have hδ : (2*h^3)*|ψ i| ≤ (2*B/log 2)*h^3*ℓ*T := by
    have h₁ : 1 ≤ T/log 2 := (one_le_div hlog₂).mpr hT
    have h₂ : 0 ≤ (2*h^3)*(B*ℓ) := by positivity
    calc
      _ ≤ (2*h^3)*(B*ℓ) := mul_le_mul_of_nonneg_left (hk i) (by positivity)
      _ ≤ ((2*h^3)*(B*ℓ))*(T/log 2) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ h₂
      _ = _ := by ring
  have hV : 2*V ≤ (4*v*A*B^2*F)*h^3*ℓ*T := by
    have hll := mul_le_mul_of_nonneg_left hFl hℓ
    calc
      _ = ((4*v*A*B^2)*h^3)*(ℓ*ℓ) := by dsimp only [V]; ring
      _ ≤ ((4*v*A*B^2)*h^3)*(ℓ*(F*T)) := mul_le_mul_of_nonneg_left hll (by positivity)
      _ = _ := by ring
  change (2*s₀)*(∑ m : Fin (n+1), |ψ m| *|r m|) ≤ C*h^3*ℓ*T
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m : Fin (n+1),
      ((2*h^4)*(if m∈I then U m else 0)+(2*h^3)*(if m=i then |ψ m| else 0)+
        (if m=0 ∨ m=Fin.last n then V else 0)) :=
      Finset.sum_le_sum (fun m _ => hpart m)
    _ = (2*h^4)*(∑ m ∈ I, U m)+(2*h^3)*|ψ i|+2*V := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        hU,legendreEndpoint_indicator_sum hn V]
      simp
    _ ≤ (2*D)*h^3*ℓ*T+(2*B/log 2)*h^3*ℓ*T+(4*v*A*B^2*F)*h^3*ℓ*T :=
      add_le_add (add_le_add hD₁ hδ) hV
    _ = _ := by dsimp only [C]; ring

end
end PersymmetricExtremals.Finite.CosineModel
