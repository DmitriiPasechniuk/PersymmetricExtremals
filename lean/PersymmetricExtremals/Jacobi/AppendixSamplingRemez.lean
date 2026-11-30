import PersymmetricExtremals.Jacobi.AppendixSamplingRemezExterior
import PersymmetricExtremals.Jacobi.AppendixGaussExactness

namespace PersymmetricExtremals

open Polynomial Real Set MeasureTheory
noncomputable section

private theorem sampling_omitted_interval_weight {γ δ : ℝ} (hγ : -1<γ) (_hδ : 0<δ) :
    (∫ x in (-1:ℝ)..(-1+δ), (1+x)^γ)=δ^(γ+1)/(γ+1) := by
  have H := intervalIntegral.integral_comp_add_right (f := fun x : ℝ => x^γ) (a := -1) (b := -1+δ) 1
  rw [show (-1:ℝ)+1=0 by ring,show -1+δ+1=δ by ring] at H
  have H' : (∫ x in (-1:ℝ)..(-1+δ), (1+x)^γ)=∫ x in (0:ℝ)..δ, x^γ := by
    calc
      _ = ∫ x in (-1:ℝ)..(-1+δ), (x+1)^γ := by
        apply intervalIntegral.integral_congr
        intro x _
        change (1+x)^γ=(x+1)^γ
        rw [add_comm 1]
      _ = _ := H
  rw [H',integral_rpow (Or.inl hγ),zero_rpow (by linarith only [hγ]),sub_zero]

/-- The weighted squared norm over (-1,1) is controlled by the retained interval when the
omitted endpoint layer has width at most (L/m²). -/
theorem appendix_sampling_remez_clipped_algebraic {γ L : ℝ} (hγ : -1/2<γ) (hL : 0<L) :
    ∃ C > (0:ℝ), ∀ m : ℕ, 0<m → ∀ P : ℝ[X], P.natDegree≤m →
      ∀ δ : ℝ, 0<δ → δ≤1 → δ≤L/(m:ℝ)^2 →
      (∫ x in (-1:ℝ)..1, |P.eval x|^2*(1+x)^γ)≤
        C*(∫ x in (-1+δ)..1, |P.eval x|^2*(1+x)^γ) := by
  let b := 2*γ+1
  let B := 4*L
  have hb : 0<b := by dsimp only [b]; linarith only [hγ]
  have hB : 0<B := by dsimp only [B]; positivity
  have hγ' : -1<γ := by linarith only [hγ]
  have hγ₀ : 0<γ+1 := by linarith
  obtain ⟨η,hη,_,hAbs⟩ := appendix_sampling_norm_absorption (by norm_num : (0:ℝ)≤1) hb.le
  obtain ⟨D,hD,hCompare⟩ := appendix_sampling_clipped_density_comparison hγ hB hη
  obtain ⟨K,hK,hExt⟩ := appendix_sampling_weighted_exterior hb (show 0<2*B by positivity)
  let Ktotal := 1+(8*K*D)*B^(γ+1)/(γ+1)
  have hC : 0<Ktotal := by dsimp only [Ktotal]; positivity
  refine ⟨Ktotal,hC,?_⟩
  intro m hm P hP δ hδ hδ₁ hδL
  let s := m+1
  let M := (s:ℝ)
  let x₀ := (-1:ℝ)+δ
  let d := 1-δ/2
  let e := δ/2
  let Q := P.comp (C d*X+C e)
  let G (x : ℝ) := |P.eval x|^2*(1+x)^γ
  let I := ∫ x in x₀..1, G x
  let F := appendixSamplingClippedAngularWeight γ δ
  let J := ∫ t in (-π)..π, |Q.eval (cos t)|^2*appendixSamplingSmoothWeight 1 b s t
  have hm₀ : (0:ℝ)<m := by exact_mod_cast hm
  have hM : 0<M := by dsimp only [M,s]; positivity
  have hd₁ : 1/2≤d := by dsimp only [d]; linarith only [hδ₁]
  have hd : 0<d := (by norm_num : (0:ℝ)<1/2).trans_le hd₁
  have hx₀ : -1≤x₀ := le_add_of_nonneg_right hδ.le
  have hx₁ : x₀≤1 := by dsimp only [x₀]; linarith only [hδ₁]
  have hδB : δ≤B/M^2 := by
    have hms : M≤2*(m:ℝ) := by
      have H : m+1≤2*m := by omega
      dsimp only [M,s]
      exact_mod_cast H
    have hS := pow_le_pow_left₀ hM.le hms 2
    apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    calc
      _ ≤ (L/(m:ℝ)^2)*(2*(m:ℝ))^2 :=
        mul_le_mul hδL hS (sq_nonneg _) (by positivity)
      _ = _ := by dsimp only [B]; field_simp [hm₀.ne']; ring
  have hQ : Q.natDegree≤m := by
    have hDg : (C d*X+C e:ℝ[X]).natDegree≤1 := by
      refine (natDegree_add_le ..).trans ?_
      have h := natDegree_C_mul_le d (X:ℝ[X])
      simpa only [natDegree_X,natDegree_C,max_zero] using h
    refine natDegree_comp_le.trans ?_
    exact (Nat.mul_le_mul_left _ hDg).trans (by simpa only [mul_one] using hP)
  have hF : IntervalIntegrable F volume (-π) π :=
    (appendix_sampling_clipped_angular_continuous γ hδ hδ₁).intervalIntegrable _ _
  have hN (x : ℝ) (hx : x∈Icc x₀ 1) : 0≤G x := by
    have hax : 0≤1+x := by linarith only [hx₀,hx.1]
    exact mul_nonneg (sq_nonneg _) (rpow_nonneg hax _)
  have hI : 0≤I := intervalIntegral.integral_nonneg hx₁ hN
  have hNorm : J≤(8*D)*I := by
    have H := hAbs s (Nat.succ_pos _) Q (Nat.le_succ_of_le hQ) F hF
      (appendix_sampling_clipped_angular_nonneg γ hδ.le hδ₁) D hD
      (fun t ht₀ ht₁ => hCompare s (Nat.succ_pos _) δ hδ hδ₁ hδB t ht₀ ht₁)
    change J≤(2*D)*(∫ t in (-π)..π, |Q.eval (cos t)|^2*F t) at H
    have hT := appendix_sampling_clipped_weight_transport γ hδ hδ₁ P
    change (∫ t in (-π)..π, |Q.eval (cos t)|^2*F t)=(2/d)*I at hT
    rw [hT] at H
    have hp : 2/d≤(4:ℝ) := (div_le_iff₀ hd).mpr (by linarith only [hd₁])
    exact H.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hI) (by positivity)).trans_eq (by ring))
  have hBound (x : ℝ) (hx : x∈Icc (-1:ℝ) x₀) : |P.eval x|^2≤(8*K*D)*M^(b+1)*I := by
    let y := (x-e)/d
    have hY₁ : y≤ -1 := (div_le_iff₀ hd).mpr (by dsimp only [x₀,d,e] at hx ⊢; linarith only [hx.2])
    have hY₀' : -1-δ/d≤y := by
      apply (le_div_iff₀ hd).mpr
      rw [show (-1-δ/d)*d= -d-δ by field_simp [hd.ne']]
      dsimp only [d,e]
      linarith only [hx.1]
    have hδ' : δ/d≤(2*B)/M^2 := by
      have H : 1/d≤(2:ℝ) := (div_le_iff₀ hd).mpr (by linarith only [hd₁])
      calc
        _ = δ*(1/d) := by ring
        _ ≤ (B/M^2)*2 := mul_le_mul hδB H (by positivity) (by positivity)
        _ = _ := by ring
    have hY : y∈Icc (-1-(2*B)/M^2) (-1:ℝ) := ⟨(sub_le_sub_left hδ' _).trans hY₀',hY₁⟩
    have h := hExt s (Nat.succ_pos _) Q (Nat.lt_succ_of_le hQ) y hY
    have hYQ : Q.eval y=P.eval x := by
      simp only [Q,eval_comp,eval_add,eval_mul,eval_C,eval_X]
      congr 1
      dsimp only [y]
      field_simp [hd.ne']
      ring
    rw [hYQ] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))).trans_eq (by ring)
  have hInt : IntervalIntegrable G volume (-1) 1 := by
    have h := appendix_jacobi_integrable (a := (0:ℝ)) (by norm_num) hγ' (P^2)
    simpa only [G,rpow_zero,one_mul,eval_pow,sq_abs,mul_comm] using h
  have hInt₀ : IntervalIntegrable G volume (-1) x₀ := hInt.mono_set (by
    rw [uIcc_of_le hx₀,uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    exact Icc_subset_Icc_right hx₁)
  have hInt₁ : IntervalIntegrable G volume x₀ 1 := hInt.mono_set (by
    rw [uIcc_of_le hx₁,uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    exact Icc_subset_Icc_left hx₀)
  let A := (8*K*D)*M^(b+1)*I
  have hOmitted : (∫ x in (-1:ℝ)..x₀, G x)≤A*(δ^(γ+1)/(γ+1)) := by
    have hWeight := appendix_jacobi_integrable (a := (0:ℝ)) (by norm_num) hγ' (1:ℝ[X])
    have hW : IntervalIntegrable (fun x : ℝ => (1+x)^γ) volume (-1) 1 := by
      simpa only [rpow_zero,eval_one,one_mul,mul_one] using hWeight
    have hW₀ := hW.mono_set (c := -1) (d := x₀) (by
      rw [uIcc_of_le hx₀,uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
      exact Icc_subset_Icc_right hx₁)
    rw [← sampling_omitted_interval_weight hγ' hδ,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hx₀ hInt₀ (hW₀.const_mul A)
    intro x hx
    have hWpos : 0≤(1+x)^γ := rpow_nonneg (by linarith only [hx.1]) _
    exact mul_le_mul_of_nonneg_right (hBound x hx) hWpos
  have hPowers : M^(b+1)*δ^(γ+1)≤B^(γ+1) := by
    have H := (le_div_iff₀ (sq_pos_of_pos hM)).mp hδB
    have H' : M^2*δ≤B := (show M^2*δ=δ*M^2 by ring).le.trans H
    have H₂ := rpow_le_rpow (by positivity : 0≤M^2*δ) H' hγ₀.le
    rw [mul_rpow (sq_nonneg _) hδ.le,←rpow_two M,←rpow_mul hM.le] at H₂
    have hE : 2*(γ+1)=b+1 := by dsimp only [b]; ring
    rwa [hE] at H₂
  have hFinal : A*(δ^(γ+1)/(γ+1))≤(Ktotal-1)*I := by
    have H := mul_le_mul_of_nonneg_left hPowers ((mul_nonneg (by positivity : 0≤8*K*D) hI))
    have H' := div_le_div_of_nonneg_right H hγ₀.le
    exact (H'.trans_eq (by dsimp only [Ktotal]; ring)).trans_eq' (by dsimp only [A]; ring)
  change (∫ x in (-1:ℝ)..1, G x)≤Ktotal*I
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt₀ hInt₁]
  change (∫ x in (-1:ℝ)..x₀, G x)+I≤Ktotal*I
  nlinarith only [hOmitted,hFinal]

end
end PersymmetricExtremals
