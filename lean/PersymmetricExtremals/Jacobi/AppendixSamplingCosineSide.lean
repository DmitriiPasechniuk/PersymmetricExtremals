import PersymmetricExtremals.Jacobi.AppendixSamplingMarcinkiewiczAveraged
import PersymmetricExtremals.Jacobi.AppendixSamplingRemez
import PersymmetricExtremals.Jacobi.AppendixSamplingCosineDensity

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The weighted Marcinkiewicz estimate for the angular densities in A.11. -/
theorem appendix_sampling_weighted_marcinkiewicz {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 2≤m → ∀ {N : ℕ}, ∀ θ : Fin N → ℝ,
      (∀ i, θ i∈Icc 0 π) → (∀ i j, i≠j → 1/(2*(m:ℝ))≤|θ i-θ j|) →
      ∀ P : ℝ[X], P.natDegree≤m →
      (∑ i : Fin N, (1/(m:ℝ))*appendixAngularAverage a b m (θ i)*|P.eval (cos (θ i))|^2)≤
        C*(∫ u in (-π)..π, |P.eval (cos u)|^2*appendixAngularWeight a b u) := by
  obtain ⟨K,hK,hMZ⟩ := appendix_sampling_marcinkiewicz_averaged
    ((by norm_num : (-1:ℝ)<0).trans_le ha) ((by norm_num : (-1:ℝ)<0).trans_le hb)
  obtain ⟨A,hA,hNorm⟩ := appendix_sampling_average_norm_to_raw ha hb
  refine ⟨K*A,mul_pos hK hA,?_⟩
  intro m hm N θ hθ hsep P hP
  exact ((hMZ m (zero_lt_two.trans_le hm) θ hθ hsep P hP).trans
    (mul_le_mul_of_nonneg_left (hNorm m hm P hP) hK.le)).trans_eq (by ring)

/-- The weighted Remez estimate for the one omitted angular arc in A.11. -/
theorem appendix_sampling_weighted_remez {β : ℝ} (hβ : -1<β) {B : ℝ} (hB : 0<B) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0<m → B≤(m:ℝ) → ∀ P : ℝ[X], P.natDegree≤m →
      let α := π-B/(m:ℝ)
      (∫ t in (-π)..π, |P.eval (cos t)|^2*appendixAngularWeight 1 (β+3/2) t)≤
        C*(∫ t in (-α)..α, |P.eval (cos t)|^2*appendixAngularWeight 1 (β+3/2) t) := by
  let γ := β/2+1/4
  let L := B^2/2
  have hγ : -1/2<γ := by dsimp only [γ]; linarith only [hβ]
  have hL : 0<L := by dsimp only [L]; positivity
  obtain ⟨C,hC,hR⟩ := appendix_sampling_remez_clipped_algebraic hγ hL
  refine ⟨C,hC,?_⟩
  intro m hm hBm P hP
  let u := B/(m:ℝ)
  let α := π-u
  let δ := 1+cos α
  let F (t : ℝ) := |P.eval (cos t)|^2*appendixAngularWeight 1 (β+3/2) t
  let G (x : ℝ) := |P.eval x|^2*(1+x)^γ
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  have hu : 0<u := div_pos hB hM
  have hu₁ : u≤1 := (div_le_one hM).mpr hBm
  have huπ : u≤π := hu₁.trans (by linarith only [pi_gt_three])
  have hα : 0≤α := sub_nonneg.mpr huπ
  have hαπ : α≤π := sub_le_self _ hu.le
  have hδEq : δ=1-cos u := by dsimp only [δ,α]; rw [cos_pi_sub,sub_eq_add_neg]
  have hδ : 0<δ := by
    rw [hδEq]
    apply sub_pos.mpr
    rw [←cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi (by norm_num) huπ hu
  have hδ₁ : δ≤1 := by
    rw [hδEq]
    have h := cos_nonneg_of_mem_Icc (x := u) ⟨by linarith only [hu,pi_pos],by linarith only [hu₁,pi_gt_three]⟩
    linarith only [h]
  have hδL : δ≤L/(m:ℝ)^2 := by
    rw [hδEq]
    have hE := cos_two_mul' (u/2)
    rw [show 2*(u/2)=u by ring] at hE
    have hSin := sin_le (show 0≤u/2 by linarith only [hu])
    have hS : 0≤sin (u/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith only [hu]) (by linarith only [huπ,pi_pos])
    have H := pow_le_pow_left₀ hS hSin 2
    have H' : 1-cos u≤u^2/2 := by nlinarith only [H,hE,sin_sq_add_cos_sq (u/2)]
    exact H'.trans_eq (by dsimp only [u,L]; rw [div_pow]; ring)
  have hMove (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤π) :
      (∫ u in (-t)..t, F u)=(2:ℝ)^(-γ)*(∫ x in cos t..1, G x) := by
    have H := appendix_cosine_sampling_transport hβ 0 (by norm_num) P ht₀ ht₁
    dsimp only at H
    simpa only [sub_zero,sub_self,zero_add,one_mul,add_zero,div_one,F,G,γ] using H
  have hFull := hMove π pi_pos.le le_rfl
  have hCut := hMove α hα hαπ
  rw [cos_pi] at hFull
  have hCut' : cos α= -1+δ := by dsimp only [δ]; ring
  rw [hCut'] at hCut
  change (∫ t in (-π)..π, F t)≤C*(∫ t in (-α)..α, F t)
  rw [hFull,hCut]
  exact (mul_le_mul_of_nonneg_left (hR m hm P hP δ hδ hδ₁ hδL) (by positivity)).trans_eq (by ring)

/-- The full three-step estimate on the affine cosine grid. -/
theorem appendix_sampling_cosine_side {β : ℝ} (hβ : -1<β) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∃ n₀ : ℕ, ∀ n≥n₀,
      let N := (n:ℝ)+1
      let m := (n+1)/2+1
      let α := π-B/(m:ℝ)
      let Y := appendixAngularWeight 1 (β+3/2)
      (∀ k : Fin (n+1), appendixPolynomialWeight hβ k≤
        C/(m:ℝ)*appendixAngularAverage 1 (β+3/2) m (modelAngle β k)) ∧
      (∀ i j : Fin (n+1), i≠j → 1/(2*(m:ℝ))≤|modelAngle β i-modelAngle β j|) ∧
      (∀ t : ℝ, |t|≤α →
        let x := (1-epsilon β n)*cos t+epsilon β n
        (1/2)*(1+cos t)≤1+x ∧ 1+x≤(3/2)*(1+cos t) ∧ 1/N^2≤1+x ∧ 1/N^2≤1+cos t ∧ x≤1) ∧
      ∀ f : ℝ[X], f.natDegree≤m →
        let T (t : ℝ) := f.eval ((1-epsilon β n)*cos t+epsilon β n)
        (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|f.eval ((shiftedNodes hβ n).value k)|^2)≤
          C*(∫ t in (-π)..π, |T t|^2*Y t) ∧
        (∫ t in (-π)..π, |T t|^2*Y t)≤C*(∫ t in (-α)..α, |T t|^2*Y t) ∧
        (∫ t in (-α)..α, |T t|^2*Y t)≤C*(∫ x in (-1+1/N^2)..1, |f.eval x|^2*(1+x)^(β/2+1/4)) := by
  have hb : 0≤β+3/2 := by linarith only [hβ]
  obtain ⟨A,hA,hWeights⟩ := appendix_cosine_sampling_weight hβ
  obtain ⟨nS,hSep⟩ := appendix_model_angles_sampling_separation hβ
  obtain ⟨B,D,hBπ,hD,hDom,nD,hClip⟩ := appendix_cosine_sampling_clipped hβ
  have hB : 0<B := pi_pos.trans_le hBπ
  obtain ⟨K,hK,hMZ⟩ := appendix_sampling_weighted_marcinkiewicz (by norm_num : (0:ℝ)≤1) hb
  obtain ⟨R,hR,hRemez⟩ := appendix_sampling_weighted_remez hβ hB
  let C := max A (max (A*K) (max R D))
  have hC : 0<C := hA.trans_le (le_max_left _ _)
  let n₀ := max nS (max nD (2*⌈B⌉₊+2))
  refine ⟨B,C,hB,hC,n₀,?_⟩
  intro n hn
  let m := (n+1)/2+1
  let θ (k : Fin (n+1)) := modelAngle β k
  let Y := appendixAngularWeight 1 (β+3/2)
  let α := π-B/(m:ℝ)
  have hnS : nS≤n := (le_max_left _ _).trans hn
  have hnD : nD≤n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnB : 2*⌈B⌉₊+2≤n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hN : 2≤n+1 := by omega
  have hm : 2≤m := by dsimp only [m]; omega
  have hm₀ : 0<m := zero_lt_two.trans_le hm
  have hBm : B≤(m:ℝ) := by
    have H : ⌈B⌉₊≤m := by dsimp only [m]; omega
    exact (Nat.le_ceil B).trans (by exact_mod_cast H)
  have hθ : ∀ k, θ k∈Icc 0 π := by
    obtain ⟨a,b,ha,hb,hAngles⟩ := appendix_angles_by_size hβ
    intro k
    obtain ⟨_,_,_,_,hPos,_,hLim,_⟩ := hAngles n k
    exact ⟨(by positivity : 0≤a*((k.val:ℝ)+1)/((n:ℝ)+1)).trans hPos,
      sub_nonneg.mp ((by positivity : 0≤a*(appendixFarIndex k:ℝ)/((n:ℝ)+1)).trans hLim)⟩
  have hW : ∀ k : Fin (n+1), appendixPolynomialWeight hβ k≤
      C/(m:ℝ)*appendixAngularAverage 1 (β+3/2) m (θ k) := by
    intro k
    have hA₀ : 0≤appendixAngularAverage 1 (β+3/2) m (θ k) := by
      unfold appendixAngularAverage
      exact mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg
        (by
          have h : 0≤1/(m:ℝ) := by positivity
          linarith only [h])
        (fun t _ => appendix_angular_weight_nonneg 1 (β+3/2) t))
    exact (hWeights n hN k).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hA₀)
  refine ⟨hW,hSep n hnS,?_,?_⟩
  · intro t ht
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hDom n t ht
    exact ⟨h₀,h₁,h₂,appendix_cosine_sampling_arc_floor n hBπ ht,h₃⟩
  intro f hf
  let e := epsilon β n
  let P := f.comp (Polynomial.C (1-e)*X+Polynomial.C e)
  let T (t : ℝ) := f.eval ((1-e)*cos t+e)
  let Z := ∫ t in (-π)..π, |T t|^2*Y t
  let Z' := ∫ t in (-α)..α, |T t|^2*Y t
  let I := ∫ x in (-1+1/((n:ℝ)+1)^2)..1, |f.eval x|^2*(1+x)^(β/2+1/4)
  have hP : P.natDegree≤m := by
    have hDg : (Polynomial.C (1-e)*X+Polynomial.C e:ℝ[X]).natDegree≤1 := by
      refine (natDegree_add_le ..).trans ?_
      have h := natDegree_C_mul_le (1-e) (X:ℝ[X])
      simpa only [natDegree_X,natDegree_C,max_eq_left (Nat.zero_le _)] using h
    refine natDegree_comp_le.trans ?_
    exact (Nat.mul_le_mul_left _ hDg).trans (by simpa only [mul_one] using hf)
  have hEval (t : ℝ) : P.eval (cos t)=T t := by simp only [P,T,eval_comp,eval_add,eval_mul,eval_C,eval_X]
  have hNode (k : Fin (n+1)) : P.eval (cos (θ k))=f.eval ((shiftedNodes hβ n).value k) := by
    rw [hEval]
    exact appendix_sampling_model_values hβ f k
  have hMain := hMZ m hm θ hθ (hSep n hnS) P hP
  simp_rw [hEval] at hMain
  have hZ : 0≤Z := intervalIntegral.integral_nonneg (by linarith only [pi_pos])
    (fun t _ => mul_nonneg (sq_nonneg _) (appendix_angular_weight_nonneg 1 (β+3/2) t))
  have hZ' : 0≤Z' := by
    have hα : 0≤α := by
      have h : B/(m:ℝ)≤1 := (div_le_one (by exact_mod_cast hm₀ : (0:ℝ)<m)).mpr hBm
      dsimp only [α]
      linarith only [h,pi_gt_three]
    exact intervalIntegral.integral_nonneg (by linarith only [hα])
      (fun t _ => mul_nonneg (sq_nonneg _) (appendix_angular_weight_nonneg 1 (β+3/2) t))
  have hI : 0≤I := by
    have hN : 1≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hL : -1≤ -1+1/((n:ℝ)+1)^2 := le_add_of_nonneg_right (by positivity)
    have hU : -1+1/((n:ℝ)+1)^2≤1 := by
      have H := (div_le_one (by positivity : 0<((n:ℝ)+1)^2)).mpr (one_le_pow₀ hN (n := 2))
      linarith only [H]
    apply intervalIntegral.integral_nonneg hU
    intro x hx
    have H : 0≤1+x := by linarith only [hL,hx.1]
    exact mul_nonneg (sq_nonneg _) (rpow_nonneg H _)
  change (∑ k : Fin (n+1), appendixPolynomialWeight hβ k*|f.eval ((shiftedNodes hβ n).value k)|^2)≤C*Z ∧
    Z≤C*Z' ∧ Z'≤C*I
  constructor
  · have hAN : A*K≤C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      _ ≤ ∑ k : Fin (n+1), A*((1/(m:ℝ))*appendixAngularAverage 1 (β+3/2) m (θ k)*|T (θ k)|^2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [←hNode,hEval]
        have H := mul_le_mul_of_nonneg_right (hWeights n hN k) (sq_nonneg |T (θ k)|)
        exact H.trans_eq (by ring)
      _ ≤ C*Z := by
        rw [←Finset.mul_sum]
        exact ((mul_le_mul_of_nonneg_left hMain hA.le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right hAN hZ)
  · have hRC : R≤C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hDC : D≤C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hR' := hRemez m hm₀ hBm P hP
    simp_rw [hEval] at hR'
    exact ⟨hR'.trans (mul_le_mul_of_nonneg_right hRC hZ'),(hClip n hnD f).trans
      (mul_le_mul_of_nonneg_right hDC hI)⟩

end
end PersymmetricExtremals
