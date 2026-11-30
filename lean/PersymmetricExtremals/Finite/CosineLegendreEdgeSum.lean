import PersymmetricExtremals.Finite.CosineLegendreEdgeRegions

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set
open Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem legendreEdge_scaled_inverse_cube_sum (hβ : -1 < β) (i : Fin (n+1)) :
    (legendreStep β n)^3 * (∑ m : Fin n,
      if i.val ≤ m.val then 1/(legendreNode β n m.castSucc)^3 else 0) =
      ∑ m ∈ Finset.Ico i.val n, 1/((m:ℝ)+legendreShift β)^3 := by
  let h := legendreStep β n
  let v := legendreShift β
  have hh : 0 < h := legendreStep_pos hβ n
  have hv : 0 < v := legendreShift_pos hβ
  change h^3 * (∑ m : Fin n,
    if i.val ≤ m.val then 1/(legendreNode β n m.castSucc)^3 else 0) =
      ∑ m ∈ Finset.Ico i.val n, 1/((m:ℝ)+v)^3
  rw [Finset.mul_sum]
  have hterm (m : Fin n) : h^3 * (if i.val ≤ m.val then 1/(legendreNode β n m.castSucc)^3 else 0) =
      if i.val ≤ m.val then 1/((m.val:ℝ)+v)^3 else 0 := by
    by_cases hm : i.val ≤ m.val
    · rw [ite_eq_left hm,ite_eq_left hm]
      change h^3*(1/(((m.val:ℝ)+v)*h)^3) = _
      have q : 0 < (m.val:ℝ)+v := by positivity
      field_simp [hh.ne',q.ne']
    · rw [ite_eq_right hm,ite_eq_right hm,mul_zero]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => if i.val ≤ m then 1/((m:ℝ)+v)^3 else 0)]
  have hset : (Finset.range n).filter (fun m => i.val ≤ m) = Finset.Ico i.val n := by
    ext m
    simp [and_comm]
  rw [← Finset.sum_filter,hset]

theorem legendreEdge_sum_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let t := legendreNode β n i
      let h := legendreStep β n
      let ℓ := legendreLog t
      t ≤ π/2 →
      h^3*(∑ m : Fin n, legendreEdgeSummand β n i m) ≤
        C*(ℓ^2*h^2+1/((i.val:ℝ)+1)^2) := by
  obtain ⟨B,hB,hB'⟩ := kernel_local_uniform_bounds
  let K := (4*π^2+8*π+30)*B^2
  let C := K*(π^2+π+54)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro hi
  let t := legendreNode β n i
  let h := legendreStep β n
  let ℓ := legendreLog t
  let u := 1/((i.val:ℝ)+1)^2
  let w (m : Fin n) := if i.val ≤ m.val then 1/(legendreNode β n m.castSucc)^3 else 0
  have hh : 0 < h := legendreStep_pos hβ n
  have ht : t ∈ Ioc (0:ℝ) (π/2) := ⟨(legendreNode_mem hβ i).1,hi⟩
  have hℓ : 1 ≤ ℓ := legendreLog_ge_one ht.1 (legendreNode_mem hβ i).2.le
  have hL : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
  have hnp : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨hl,hr⟩ := hB' t ht
  have hk₁ : (π^2+4*π+6)*B^2 ≤ K := by
    dsimp [K]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
    nlinarith only [pi_pos,sq_nonneg π]
  have hk₂ : (4*π^2+2*π+24)*B^2 ≤ K := by
    dsimp [K]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
    linarith only [pi_pos]
  have hk₃ : (2*π^2+7*π+2)*B^2 ≤ K := by
    dsimp [K]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
    nlinarith only [pi_pos,sq_nonneg π]
  have hp (m : Fin n) :
      legendreEdgeSummand β n i m ≤ K*(ℓ^2*(π+1)+w m) := by
    by_cases hmi : i.val ≤ m.val
    · have hw : 0 ≤ 1/(legendreNode β n m.castSucc)^3 :=
        one_div_nonneg.mpr (pow_nonneg (legendreNode_mem hβ m.castSucc).1.le _)
      by_cases hx : legendreEdge β n m ≤ 3*π/4
      · have he := legendreEdge_middle_summand_bound hβ m hB hmi hx (fun s hs => (hr s hs).2.1)
        refine he.trans ?_
        dsimp only [w]
        rw [ite_eq_left hmi]
        calc
          _ ≤ K/(legendreNode β n m.castSucc)^3 :=
            div_le_div_of_nonneg_right hk₂ (pow_nonneg (legendreNode_mem hβ m.castSucc).1.le _)
          _ = K*(1/(legendreNode β n m.castSucc)^3) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hK.le
      · have he := legendreEdge_far_summand_bound hβ m hB hmi (lt_of_not_ge hx)
          (fun s hs => (hr s hs).2.1) (fun s hs => (hr s hs).2.2)
        refine (he.trans hk₃).trans ?_
        dsimp only [w]
        rw [ite_eq_left hmi]
        have hp₁ : 1 ≤ ℓ^2*(π+1) := by
          have h0 := mul_le_mul_of_nonneg_right hL (show 0 ≤ π+1 by positivity)
          linarith only [h0,pi_pos]
        have hp₂ : 1 ≤ ℓ^2*(π+1)+1/(legendreNode β n m.castSucc)^3 := by
          linarith only [hp₁,hw]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₂ hK.le
    · have he := legendreEdge_left_summand_bound hβ m hB hi (lt_of_not_ge hmi) hl
      refine he.trans ?_
      dsimp only [w]
      rw [ite_eq_right hmi,add_zero]
      calc
        _ ≤ K*ℓ^2*legendreNode β n m.succ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁ (sq_nonneg _))
            (legendreNode_mem hβ m.succ).1.le
        _ ≤ K*ℓ^2*(π+1) := mul_le_mul_of_nonneg_left
          (by linarith only [(legendreNode_mem hβ m.succ).2]) (by positivity)
        _ = _ := by ring
  have hnh : (n:ℝ)*h ≤ π := by
    have hv := legendreShift_pos hβ
    have hle : (n:ℝ) ≤ (n:ℝ)+2*legendreShift β := by linarith only [hv]
    exact (mul_le_mul_of_nonneg_right hle hh.le).trans_eq (legendreStep_mul hβ n)
  have hw' : h^3*(∑ m : Fin n, w m) ≤ 54*u := by
    have he := legendreEdge_scaled_inverse_cube_sum hβ i
    change h^3*(∑ m : Fin n, w m) = _ at he
    rw [he]
    have h := legendre_inverse_cube_sum hβ i.val n (Nat.le_of_lt_succ i.isLt)
    simpa only [u,mul_one_div] using h
  have h₁ : ℓ^2*(π+1)*((n:ℝ)*h)*h^2 ≤ (π*(π+1))*(ℓ^2*h^2) := by
    calc
      _ ≤ ℓ^2*(π+1)*π*h^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnh (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  change h^3*(∑ m : Fin n, legendreEdgeSummand β n i m) ≤ C*(ℓ^2*h^2+u)
  calc
    _ ≤ h^3*(∑ m : Fin n, K*(ℓ^2*(π+1)+w m)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hp m)) (pow_nonneg hh.le _)
    _ = K*(ℓ^2*(π+1)*((n:ℝ)*h)*h^2 + h^3*(∑ m : Fin n, w m)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ K*((π*(π+1))*(ℓ^2*h^2)+54*u) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ hw') hK.le
    _ ≤ K*((π^2+π+54)*(ℓ^2*h^2+u)) := by
      have ha : 0 ≤ 54*(ℓ^2*h^2) := by positivity
      have hb : 0 ≤ (π^2+π)*u := by positivity
      apply mul_le_mul_of_nonneg_left _ hK.le
      linarith only [ha,hb,show (π*(π+1))*(ℓ^2*h^2)=(π^2+π)*(ℓ^2*h^2) by ring,
        show (π^2+π+54)*(ℓ^2*h^2+u)=
          (π^2+π)*(ℓ^2*h^2)+54*u+54*(ℓ^2*h^2)+(π^2+π)*u by ring]
    _ = _ := by dsimp [C]; ring

end
end PersymmetricExtremals.Finite.CosineModel
