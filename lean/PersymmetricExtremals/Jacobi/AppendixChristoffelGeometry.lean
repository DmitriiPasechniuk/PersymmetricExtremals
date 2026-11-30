import PersymmetricExtremals.Jacobi.AppendixFineNodeError
import PersymmetricExtremals.Jacobi.AppendixModelPolynomialWeight
import PersymmetricExtremals.Jacobi.AppendixWeightRateSums

namespace PersymmetricExtremals

open Real Set Finite.CosineModel
noncomputable section

/-- The printed set A_{1/2}, using the shifted model nodes. -/
def appendixChristoffelCentral {β : ℝ} (hβ : -1<β) (n : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => 1/2≤(shiftedNodes hβ n).value i

theorem appendix_mem_christoffel_central {β : ℝ} (hβ : -1<β) {n : ℕ} {i : Fin (n+1)} :
    i∈appendixChristoffelCentral hβ n ↔ 1/2≤(shiftedNodes hβ n).value i := by
  simp [appendixChristoffelCentral]

/-- (A.9) in the nearest-edge scale used to sum (A.21). -/
theorem appendix_christoffel_node_error {β : ℝ} (hβ : -1<β) :
    ∃ C>0, ∀ n : ℕ, ∀ i : Fin (n+1),
      |(articleNodes β hβ (n+1)).value i-(shiftedNodes hβ n).value i|≤
        C/(((n:ℝ)+1)^2*(appendixPairEdgeIndex i:ℝ)) := by
  obtain ⟨C,hC,h⟩ := appendix_node_error hβ
  refine ⟨C,hC,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let k := (appendixPairEdgeIndex i:ℝ)
  let r := (appendixFarIndex i:ℝ)
  have hN : 0<N := by unfold N; positivity
  have hk : 0<k := by unfold k; exact_mod_cast appendixPairEdgeIndex_pos i
  have hkr : k≤r := by unfold k r appendixPairEdgeIndex; exact_mod_cast min_le_right (i.val+1) (appendixFarIndex i)
  change |(articleNodes β hβ (n+1)).value i-(shiftedNodes hβ n).value i|≤C/(N^2*k)
  rw [mul_comm (N^2) k,←div_div]
  apply (le_div_iff₀ (sq_pos_of_pos hN)).2
  simpa only [mul_comm] using (h n i).trans (div_le_div_of_nonneg_left hC.le hk hkr)

/-- Both top nodes approach one at the exact inverse-square scale. -/
theorem appendix_christoffel_top_locations {β : ℝ} (hβ : -1<β) :
    ∃ C>0, ∀ n : ℕ,
      1-C/((n:ℝ)+1)^2≤(shiftedNodes hβ n).value 0 ∧
      1-C/((n:ℝ)+1)^2≤(articleNodes β hβ (n+1)).value 0 := by
  obtain ⟨a,A,ha,hA,hAngles⟩ := appendix_angle_bounds hβ
  let D := |1/4-β^2|
  let U := (4/3)*A
  let C := (1+D)*U^2/2
  have hD : 0≤D := abs_nonneg _
  have hU : 0<U := by unfold U; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n
  let N := (n:ℝ)+1
  let S := shiftedSize β (n+1)
  let i : Fin (n+1) := 0
  let t := edgeAngle hβ i
  let θ := modelAngle β i
  let e := epsilon β n
  have hN : 0<N := by unfold N; positivity
  have hN₁ : 1≤N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hS : 0<S := shiftedSize_pos hβ (Nat.succ_pos n)
  have hSN : (3/4)*N≤S := (appendix_model_shifted_size_bounds hβ n).1
  obtain ⟨_,ht,_,hθ,_,_,_,_⟩ := hAngles n i
  have hB : A/S≤U/N := by
    calc
      _ ≤ A/((3/4)*N) := div_le_div_of_nonneg_left hA.le (by positivity) hSN
      _ = _ := by unfold U; field_simp [hN.ne']
  have ht₁ : t≤U/N := (show t≤A/S from by simpa only [i,Fin.val_zero,Nat.cast_zero,zero_add,mul_one] using ht).trans hB
  have hθ₁ : θ≤U/N := (show θ≤A/S from by simpa only [i,Fin.val_zero,Nat.cast_zero,zero_add,mul_one] using hθ).trans hB
  have ht₀ : 0≤t := (edgeAngle_properties hβ i).1.1.le
  have hθ₀ : 0≤θ := by unfold θ modelAngle; positivity
  have htSq : t^2≤(U/N)^2 := pow_le_pow_left₀ ht₀ ht₁ 2
  have hθSq : θ^2≤(U/N)^2 := pow_le_pow_left₀ hθ₀ hθ₁ 2
  have hS₁ : (3/4:ℝ)≤S := by linarith only [hSN,hN₁]
  have hS₂ : 1≤4*S^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hS₁ 2
    linarith only [h]
  have he : |e|≤D := by
    change |epsilon β n|≤D
    rw [appendix_epsilon_abs]
    exact div_le_self hD hS₂
  have hAffine : 0≤1-e := sub_nonneg.mpr (epsilon_lt_one hβ).le
  have hAffine' : 1-e≤1+D := by linarith only [(neg_le_abs e).trans he]
  have hNorm : (1+D)*((U/N)^2/2)=C/N^2 := by unfold C; ring
  constructor
  · change 1-C/N^2≤(shiftedNodes hβ n).value i
    rw [appendix_shiftedNodes_value_cos hβ i]
    change 1-C/N^2≤(1-e)*cos θ+e
    have h₁ : 1-cos θ≤(U/N)^2/2 := by
      linarith only [one_sub_sq_div_two_le_cos (x := θ),hθSq]
    have h₂ := mul_le_mul hAffine' h₁ (sub_nonneg.mpr (cos_le_one θ))
      (by positivity : 0≤1+D)
    rw [hNorm] at h₂
    linarith only [h₂]
  · change 1-C/N^2≤(articleNodes β hβ (n+1)).value i
    rw [←(edgeAngle_properties hβ i).2]
    change 1-C/N^2≤cos t
    have h₁ : 1-cos t≤(U/N)^2/2 := by
      linarith only [one_sub_sq_div_two_le_cos (x := t),htSq]
    have h₂ : (U/N)^2/2≤(1+D)*((U/N)^2/2) :=
      le_mul_of_one_le_left (by positivity) (by linarith only [hD])
    rw [hNorm] at h₂
    linarith only [h₁,h₂]

/-- For large sizes the two possible top evaluation points are separated from
each far-node segment, while the central indices have κ_k=k. -/
theorem appendix_christoffel_geometry {β : ℝ} (hβ : -1<β) :
    ∃ N₀≥(3:ℝ), ∀ n : ℕ, N₀≤(n:ℝ)+1 →
      (0 : Fin (n+1))∈appendixChristoffelCentral hβ n ∧
      (∀ i∈appendixChristoffelCentral hβ n, appendixPairEdgeIndex i=i.val+1) ∧
      ∀ i∉appendixChristoffelCentral hβ n,
        ∀ x∈uIcc ((shiftedNodes hβ n).value i) ((articleNodes β hβ (n+1)).value i),
          (1/3:ℝ)≤|x-(shiftedNodes hβ n).value 0| ∧
          (1/3:ℝ)≤|x-(articleNodes β hβ (n+1)).value 0| := by
  obtain ⟨A,hA,hNode⟩ := appendix_christoffel_node_error hβ
  obtain ⟨B,hB,hTop⟩ := appendix_christoffel_top_locations hβ
  let D := |1/4-β^2|
  let δ := β/2+1/4
  let N₀ := 3+12*(A+B)+16*D+5*|δ|
  have hD : 0≤D := abs_nonneg _
  have hδ : 0≤|δ| := abs_nonneg _
  refine ⟨N₀,by unfold N₀; linarith only [hA,hB,hD,hδ],?_⟩
  intro n hn
  let N := (n:ℝ)+1
  let S := shiftedSize β (n+1)
  let e := epsilon β n
  have hN : 0<N := by unfold N; positivity
  have hN₁ : 1≤N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hS : 0<S := shiftedSize_pos hβ (Nat.succ_pos n)
  have hNS : N≤N^2 := by nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN₁)]
  have hn' : 3+12*(A+B)+16*D+5*|δ|≤N := hn
  have hNA : A/N^2≤1/12 := (div_le_iff₀ (sq_pos_of_pos hN)).2
    (by linarith only [hA,hB,hD,hδ,hn',hNS])
  have hNB : B/N^2≤1/12 := (div_le_iff₀ (sq_pos_of_pos hN)).2
    (by linarith only [hA,hB,hD,hδ,hn',hNS])
  have hTop₀ := (hTop n).1
  have hTop₁ := (hTop n).2
  change 1-B/N^2≤(shiftedNodes hβ n).value 0 at hTop₀
  change 1-B/N^2≤(articleNodes β hβ (n+1)).value 0 at hTop₁
  refine ⟨(appendix_mem_christoffel_central hβ).2 (by linarith only [hNB,hTop₀]),?_,?_⟩
  · intro i hi
    have hz := (appendix_mem_christoffel_central hβ).1 hi
    apply min_eq_left
    by_contra! hRev
    have hS₀ : S≤(6/5)*N := by
      have hEq : S=N+δ := by unfold S shiftedSize N δ; push_cast; ring
      rw [hEq]
      linarith only [hn',hA,hB,hD,le_abs_self δ]
    have hNS₀ : (3/4)*N≤S := (appendix_model_shifted_size_bounds hβ n).1
    have hNsq : N≤4*S^2 := by
      have h₁ := pow_le_pow_left₀ (show 0≤(3/4)*N by positivity) hNS₀ 2
      nlinarith only [h₁,hNS,hN]
    have he : |e|≤1/16 := by
      change |epsilon β n|≤_
      rw [appendix_epsilon_abs]
      exact (div_le_iff₀ (by positivity : 0<4*S^2)).2
        (by linarith only [hA,hB,hD,hδ,hn',hNsq])
    have hIndex : N/2≤(i.val:ℝ)+1/2 := by
      have hNat : n+1≤2*i.val+1 := by
        unfold appendixFarIndex at hRev
        omega
      have hR : N≤2*(i.val:ℝ)+1 := by unfold N; exact_mod_cast hNat
      linarith only [hR]
    let θ := modelAngle β i
    have hθ : (5/12)*π≤θ := by
      change (5/12)*π≤((i.val:ℝ)+1/2)*π/S
      apply (le_div_iff₀ hS).2
      have h₁ : (5/12)*S≤(i.val:ℝ)+1/2 := by linarith only [hS₀,hIndex]
      nlinarith only [mul_le_mul_of_nonneg_right h₁ pi_pos.le]
    have hθπ : θ≤π := by
      change ((i.val:ℝ)+1/2)*π/S≤π
      apply (div_le_iff₀ hS).2
      have hi' : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hLE : (i.val:ℝ)+1/2≤S := by unfold S shiftedSize; push_cast; linarith only [hi',hβ]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hLE pi_pos.le
    have hCos : cos θ≤1/3 := by
      have h₁ : cos θ≤cos ((5/12)*π) :=
        cos_le_cos_of_nonneg_of_le_pi (by positivity) hθπ hθ
      rw [show (5/12:ℝ)*π=π/2-π/12 by ring,cos_pi_div_two_sub] at h₁
      exact h₁.trans ((sin_le (by positivity : 0≤π/12)).trans (by linarith only [pi_lt_four]))
    rw [appendix_shiftedNodes_value_cos hβ i] at hz
    change 1/2≤(1-e)*cos θ+e at hz
    have hCos₀ := neg_one_le_cos θ
    have hCos₁ := cos_le_one θ
    have he' : e≤1/16 := (le_abs_self e).trans he
    have hProd : e*(1-cos θ)≤(1/16:ℝ)*2 :=
      (mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr hCos₁)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hCos₀]) (by norm_num))
    linarith only [hz,hProd,hCos]
  · intro i hi x hx
    have hy : (shiftedNodes hβ n).value i<1/2 :=
      lt_of_not_ge fun h => hi ((appendix_mem_christoffel_central hβ).2 h)
    have hd := abs_sub_left_of_mem_uIcc hx
    have hk : (1:ℝ)≤(appendixPairEdgeIndex i:ℝ) := by exact_mod_cast appendixPairEdgeIndex_pos i
    have hErr : |x-(shiftedNodes hβ n).value i|≤1/12 := hd.trans
      ((hNode n i).trans ((div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hN)
        (by nlinarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg N)])).trans hNA))
    have hxUpper : x≤1/2+1/12 := by
      have h := (le_abs_self _).trans hErr
      linarith only [h,hy]
    constructor
    · linarith only [hTop₀,hNB,hxUpper,neg_le_abs (x-(shiftedNodes hβ n).value 0)]
    · linarith only [hTop₁,hNB,hxUpper,neg_le_abs (x-(articleNodes β hβ (n+1)).value 0)]

/-- The model probability at its first node has the two-sided printed scale. -/
theorem appendix_christoffel_top_weight {β : ℝ} (hβ : -1<β) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ n : ℕ,
      let N := (n:ℝ)+1
      a/N≤N*appendixPolynomialWeight hβ (0:Fin (n+1)) ∧
      N*appendixPolynomialWeight hβ (0:Fin (n+1))≤b/N := by
  obtain ⟨a,b,ha,hb,hWeight⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  refine ⟨a,b,ha,hb,?_⟩
  intro n
  let N := (n:ℝ)+1
  let i : Fin (n+1) := 0
  have hN : 0<N := by unfold N; positivity
  have hFar : (appendixFarIndex (0:Fin (n+1)):ℝ)=N := by simp [N,appendixFarIndex]
  have hν : appendixNodeWeightProfile β n (0:Fin (n+1))=1/N^2 := by
    simp only [appendixNodeWeightProfile,Fin.val_zero,Nat.cast_zero,zero_add,hFar]
    change (1/N)*(1/N)*(N/N)^(β+3/2)=_
    rw [div_self hN.ne',one_rpow,mul_one]
    ring
  have h := hWeight n i
  change a*appendixNodeWeightProfile β n i≤appendixPolynomialWeight hβ i ∧
      appendixPolynomialWeight hβ i≤b*appendixNodeWeightProfile β n i ∧ _ at h
  dsimp only [i] at h
  rw [hν] at h
  have he (c : ℝ) : N*(c*(1/N^2))=c/N := by field_simp [hN.ne']
  exact ⟨(he a).symm.le.trans (mul_le_mul_of_nonneg_left h.1 hN.le),
    (mul_le_mul_of_nonneg_left h.2.1 hN.le).trans_eq (he b)⟩

/-- The nearest-edge inverse squares in (A.21) have bounded sum. -/
theorem appendix_christoffel_inverse_square_sum :
    ∃ C>0, ∀ n : ℕ, (∑ i : Fin (n+1), 1/(appendixPairEdgeIndex i:ℝ)^2)≤C := by
  obtain ⟨A,hA,h⟩ := appendix_weight_rate_sum
  have hLog : 0<log (3:ℝ) := log_pos (by norm_num)
  refine ⟨2*A/log 3,div_pos (by positivity) hLog,?_⟩
  intro n
  have hCompare (i : Fin (n+1)) : 1/(appendixPairEdgeIndex i:ℝ)^2≤
      appendixWeightRate (appendixPairEdgeIndex i)/log 3 := by
    let k := (appendixPairEdgeIndex i:ℝ)
    have hk : 1≤k := by unfold k; exact_mod_cast appendixPairEdgeIndex_pos i
    have hLog' : log 3≤log (2+k) := log_le_log (by norm_num) (by linarith only [hk])
    change 1/k^2≤(log (2+k)/k^2)/log 3
    apply (le_div_iff₀ hLog).2
    calc
      _ = log 3/k^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hLog' (sq_nonneg k)
  calc
    _ ≤ ∑ i : Fin (n+1), appendixWeightRate (appendixPairEdgeIndex i)/log 3 :=
      Finset.sum_le_sum fun i _ => hCompare i
    _ = (∑ i : Fin (n+1), appendixWeightRate (appendixPairEdgeIndex i))/log 3 := by
      rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (h n).2 hLog.le

end
end PersymmetricExtremals
