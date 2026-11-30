import PersymmetricExtremals.Finite.ChristoffelDarboux
import Mathlib.Analysis.Calculus.Taylor

namespace PersymmetricExtremals.Finite.DiscreteMeasure

open Polynomial Real Set
noncomputable section

private theorem taylor_two_bound_on_left {H : ℝ → ℝ} (hH : ContDiffOn ℝ 2 H (Iic 1))
    {B : ℝ} (hB : ∀ t<1, |iteratedDeriv 2 H t|≤B) {x y : ℝ} (hx : x≤1) (hy : y≤1) :
    |H x-H y-derivWithin H (Iic 1) y*(x-y)|≤(B/2)*(x-y)^2 := by
  by_cases hxy : y=x
  · subst x
    rw [sub_self,sub_self,mul_zero,sub_zero,abs_zero,zero_pow two_ne_zero,mul_zero]
  have hS : uIcc y x ⊆ Iic 1 := fun t ht => ht.2.trans (max_le hy hx)
  obtain ⟨ξ,hξ,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy (hH.mono hS)
  have hDiffY : DifferentiableWithinAt ℝ H (Iic 1) y := hH.differentiableOn (by norm_num) y hy
  have hd : derivWithin H (uIcc y x) y=derivWithin H (Iic 1) y :=
    (hDiffY.hasDerivWithinAt.mono hS).derivWithin (uniqueDiffOn_uIcc hxy y left_mem_uIcc)
  have ht : taylorWithinEval H 1 (uIcc y x) y x=H y+derivWithin H (Iic 1) y*(x-y) := by
    rw [show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval,iteratedDerivWithin_one,hd]
    norm_num [smul_eq_mul,mul_comm]
  rw [ht] at h
  have hEq : H x-H y-derivWithin H (Iic 1) y*(x-y)=
      iteratedDeriv 2 H ξ*(x-y)^2/2 := by
    calc
      _ = H x-(H y+derivWithin H (Iic 1) y*(x-y)) := by ring
      _ = _ := by simpa [Nat.factorial] using h
  have hξ' : ξ<1 := hξ.2.trans_le (max_le hy hx)
  rw [hEq,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (x-y)),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB ξ hξ') (sq_nonneg _))
    (by norm_num)).trans_eq (by ring)

/-- The finite Christoffel Taylor estimate (A.19). -/
theorem christoffel_taylor_bound {n : ℕ} (M : DiscreteMeasure (n+1)) {m : ℕ}
    (h₀ : 0<m) (hm : m≤n) (y : ℝ) (hy : y≤1) (hNodes : ∀ i, M.node i≤1)
    (H : ℝ → ℝ) (hH : ContDiffOn ℝ 2 H (Iic 1)) (B : ℝ)
    (hB : ∀ t<1, |iteratedDeriv 2 H t|≤B) :
    let R := M.christoffelMinimizer m y
    let Λ := M.christoffelValue m y
    let p (j : ℕ) := normalizedLeading M.reconstructed j
    let a := recurrenceLink M.reconstructed m
    |(∑ k, M.weight k*H (M.node k)*(R.eval (M.node k))^2)-H y*Λ|≤
      Λ^2*a*(|derivWithin H (Iic 1) y*(p m).eval y*(p (m-1)).eval y|+
        (B/2)*a*((p m).eval y^2+(p (m-1)).eval y^2)) := by
  let R := M.christoffelMinimizer m y
  let Λ := M.christoffelValue m y
  let p (j : ℕ) := normalizedLeading M.reconstructed j
  let a := recurrenceLink M.reconstructed m
  let Hd := derivWithin H (Iic 1) y
  let L (x : ℝ) := H x-H y-Hd*(x-y)
  let F (k : Fin (n+1)) := (R.eval (M.node k))^2
  let μ₁ := ∑ k, M.weight k*(M.node k-y)*F k
  let μ₂ := ∑ k, M.weight k*(M.node k-y)^2*F k
  let A := ∑ k, M.weight k*H (M.node k)*F k
  let E := ∑ k, M.weight k*L (M.node k)*F k
  have ha : 0≤a := by
    have he : m-1<n := by omega
    have H := recurrenceLink_pos M.reconstructed_irreducible he
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt h₀)] at H
    exact H.le
  have hMass : (∑ k, M.weight k*F k)=Λ :=
    M.christoffelMinimizer_norm h₀ (hm.trans (Nat.le_succ n)) y
  have hDecomp : A-H y*Λ=Hd*μ₁+E := by
    calc
      _ = ∑ k, M.weight k*(H (M.node k)-H y)*F k := by
        rw [←hMass,Finset.mul_sum]
        unfold A
        rw [←Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
        unfold μ₁ E
        rw [Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        unfold L
        ring
  have hE : |E|≤(B/2)*μ₂ := by
    unfold E μ₂
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul,abs_mul,abs_of_nonneg (M.positive k).le,abs_of_nonneg (sq_nonneg (R.eval (M.node k)))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (taylor_two_bound_on_left hH hB (hNodes k) hy) (M.positive k).le) (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨hμ₁,hμ₂⟩ := M.christoffel_centered_moments h₀ hm y
  change μ₁=-(Λ^2*a*(p m).eval y*(p (m-1)).eval y) at hμ₁
  change μ₂=Λ^2*a^2*((p m).eval y^2+(p (m-1)).eval y^2) at hμ₂
  change |A-H y*Λ|≤_
  rw [hDecomp]
  refine (abs_add_le _ _).trans ((add_le_add_right hE _).trans_eq ?_)
  rw [hμ₁,hμ₂]
  have hF : |Hd * (-(Λ^2*a*(p m).eval y*(p (m-1)).eval y))|=
      Λ^2*a*|Hd*(p m).eval y*(p (m-1)).eval y| := by
    rw [show Hd * (-(Λ^2*a*(p m).eval y*(p (m-1)).eval y))=
      -(Λ^2*a*(Hd*(p m).eval y*(p (m-1)).eval y)) by ring,abs_neg,abs_mul,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) ha)]
  rw [hF]
  ring

end
end PersymmetricExtremals.Finite.DiscreteMeasure
