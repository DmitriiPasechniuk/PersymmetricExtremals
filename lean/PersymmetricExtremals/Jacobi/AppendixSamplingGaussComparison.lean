import PersymmetricExtremals.Jacobi.AppendixGaussWeights
import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationData
import PersymmetricExtremals.Jacobi.AppendixSamplingCosineGeometry

namespace PersymmetricExtremals

open Polynomial Real PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The Gaussian weights in the normalized far-index scale. -/
theorem appendix_sampling_gauss_weight_profile {β : ℝ} (hβ : -1<β) :
    ∃ a A : ℝ, 0<a ∧ 0<A ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let V := (1/N)*((appendixFarIndex i:ℝ)/N)^(2*β+1)
      a*V≤appendixGaussJacobiWeight hβ i ∧ appendixGaussJacobiWeight hβ i≤A*V := by
  obtain ⟨a,A,ha,hA,hLambda⟩ := gauss_jacobi_weights hβ
  obtain ⟨b,B,hb,hB,hD⟩ := gauss_derivative_weight_profile hβ
  refine ⟨a*b,A*B,mul_pos ha hb,mul_pos hA hB,?_⟩
  intro n i
  obtain ⟨hLambda₀,hLambda₁⟩ := hLambda n i
  obtain ⟨hD₀,hD₁⟩ := hD n i
  let z := (articleNodes β hβ (n+1)).value i
  let P := Jacobi.classical (-1/2) β (n+1)
  have hD' : appendixGaussDerivativeWeight hβ i=(1-z^2)⁻¹*|P.derivative.eval z|⁻¹ ^ 2 := by
    change |P.derivative.eval z|⁻¹ ^ 2/(1-z^2)=_
    rw [div_eq_mul_inv,mul_comm]
  rw [hD'] at hD₀ hD₁
  constructor
  · exact ((mul_le_mul_of_nonneg_left hD₀ ha.le).trans hLambda₀).trans_eq' (by ring)
  · exact (hLambda₁.trans (mul_le_mul_of_nonneg_left hD₁ hA.le)).trans_eq (by ring)

/-- The unnormalized comparison weights in the two-index scale. -/
theorem appendix_sampling_raw_weight_profile {β : ℝ} (hβ : -1<β) :
    ∃ a A : ℝ, 0<a ∧ 0<A ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let ν := appendixNodeWeightProfile β n i
      a*ν≤appendixRawWeight hβ i ∧ appendixRawWeight hβ i≤A*ν := by
  obtain ⟨a,A,ha,hA,hW⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  obtain ⟨D,hD,hRatio⟩ := appendix_gap_ratio_uniform hβ
  refine ⟨a*exp (-D),A*exp D,by positivity,by positivity,?_⟩
  intro n i
  let ν := appendixNodeWeightProfile β n i
  let θ := (shiftedNodes hβ n).gapRatio (articleNodes β hβ (n+1)) i
  have hν : 0<ν := appendixNodeWeightProfile_pos β n i
  obtain ⟨hw₀,hw₁,_,_⟩ := hW n i
  obtain ⟨ht₀,ht₁⟩ := hRatio n i
  have hw : 0≤appendixPolynomialWeight hβ i := (mul_pos ha hν).le.trans hw₀
  change (a*exp (-D))*ν≤(appendixPolynomialWeight hβ i)*θ ∧
    (appendixPolynomialWeight hβ i)*θ≤(A*exp D)*ν
  constructor
  · calc
      _ = (a*ν)*exp (-D) := by ring
      _ ≤ _ := mul_le_mul hw₀ ht₀ (exp_nonneg _) hw
  · calc
      _ ≤ (A*ν)*exp D := mul_le_mul hw₁ ht₁ ((exp_nonneg _).trans ht₀) (mul_nonneg hA.le hν.le)
      _ = _ := by ring

/-- For both endpoints, the nodal majorant factors are the two powers of the normalized indices. -/
theorem appendix_jacobi_majorant_node_profiles {β : ℝ} (hβ : -1<β) :
    ∃ a A : ℝ, 0<a ∧ 0<A ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let L := ((i.val:ℝ)+1)/N
      let R := (appendixFarIndex i:ℝ)/N
      let t := edgeAngle hβ i
      let V := (t+1/N)*(π-t+1/N)^(1/2-β)
      a*(L*R^(1/2-β))≤V ∧ V≤A*(L*R^(1/2-β)) := by
  obtain ⟨a,A,ha,hA,hAngles⟩ := appendix_angles_by_size hβ
  let s := 1/2-β
  let b := min (a^s) ((A+1)^s)
  let B := max (a^s) ((A+1)^s)
  have hb : 0<b := lt_min (rpow_pos_of_pos ha _) (rpow_pos_of_pos (by positivity) _)
  have hB : 0<B := (rpow_pos_of_pos ha _).trans_le (le_max_left _ _)
  refine ⟨a*b,(A+1)*B,by positivity,by positivity,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let L := ((i.val:ℝ)+1)/N
  let R := (appendixFarIndex i:ℝ)/N
  let t := edgeAngle hβ i
  have hN : 0<N := by dsimp only [N]; positivity
  have hR₁ : (1:ℝ)≤(appendixFarIndex i:ℝ) := by exact_mod_cast appendixFarIndex_pos i
  have hR : 0<R := div_pos (zero_lt_one.trans_le hR₁) hN
  have hL : 0<L := by dsimp only [L]; positivity
  have hLR : 1/N≤L := div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) i.val)) hN.le
  have hRR : 1/N≤R := div_le_div_of_nonneg_right hR₁ hN.le
  obtain ⟨h₀,h₁,h₂,h₃,_,_,_,_⟩ := hAngles n i
  have hL₀ : a*L≤t+1/N :=
    ((mul_div_assoc a ((i.val:ℝ)+1) N).symm.le.trans h₀).trans (le_add_of_nonneg_right (by positivity))
  have hL₁ : t+1/N≤(A+1)*L := by
    have h := h₁.trans_eq (mul_div_assoc A ((i.val:ℝ)+1) N)
    change t≤A*L at h
    nlinarith only [h,hLR]
  have hR₀ : a*R≤π-t+1/N :=
    ((mul_div_assoc a (appendixFarIndex i:ℝ) N).symm.le.trans h₂).trans (le_add_of_nonneg_right (by positivity))
  have hR₁' : π-t+1/N≤(A+1)*R := by
    have h := h₃.trans_eq (mul_div_assoc A (appendixFarIndex i:ℝ) N)
    change π-t≤A*R at h
    nlinarith only [h,hRR]
  obtain ⟨hl,hu⟩ := positive_power_comparison hR ha hR₀ hR₁' s
  have hRPos : 0≤π-t+1/N := (mul_pos ha hR).le.trans hR₀
  change (a*b)*(L*R^s)≤(t+1/N)*(π-t+1/N)^s ∧
    (t+1/N)*(π-t+1/N)^s≤((A+1)*B)*(L*R^s)
  exact ⟨(mul_le_mul hL₀ hl (by positivity) ((mul_pos ha hL).le.trans hL₀)).trans_eq' (by ring),
    (mul_le_mul hL₁ hu (rpow_nonneg hRPos _) (by positivity)).trans_eq (by ring)⟩

/-- The normalized power form is the printed fifth-power Christoffel-number scale. -/
theorem appendix_gauss_weight_profile_printed (β : ℝ) (n : ℕ) (i : Fin (n+1)) :
    let N := (n:ℝ)+1
    let l := (i.val:ℝ)+1
    let k := (appendixFarIndex i:ℝ)
    (1/N)*(k/N)^(2*β+1)=N^5*(appendixNodeWeightProfile β n i)^2/(l*k)^2 := by
  intro N l k
  have hN : 0<N := by dsimp only [N]; positivity
  have hl : 0<l := by dsimp only [l]; positivity
  have hk : 0<k := by dsimp only [k]; exact_mod_cast appendixFarIndex_pos i
  have hv : 0<k/N := div_pos hk hN
  change (1/N)*(k/N)^(2*β+1)=N^5*((1/N)*(l/N)*(k/N)^(β+3/2))^2/(l*k)^2
  have hPower : ((k/N)^(β+3/2))^2=(k/N)^(2*β+1)*(k/N)^2 := by
    rw [←rpow_two ((k/N)^(β+3/2)),←rpow_mul hv.le,
      show (β+3/2)*2=(2*β+1)+2 by ring,rpow_add hv,rpow_two]
  rw [mul_pow,mul_pow,hPower]
  field_simp [hN.ne',hl.ne',hk.ne']

end
end PersymmetricExtremals
