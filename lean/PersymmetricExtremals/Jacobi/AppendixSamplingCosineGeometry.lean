import PersymmetricExtremals.Jacobi.AppendixSamplingWeights
import PersymmetricExtremals.Jacobi.AppendixPolynomialBounds
import PersymmetricExtremals.Jacobi.AppendixCanonicalWeightEstimate

namespace PersymmetricExtremals

open Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The two normalized angle scales of both node sets in terms of the endpoint indices. -/
theorem appendix_angles_by_size {β : ℝ} (hβ : -1<β) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := (n:ℝ)+1
      let L := (i.val:ℝ)+1
      let R := (appendixFarIndex i:ℝ)
      let t := edgeAngle hβ i
      let t₀ := modelAngle β i
      a*L/N≤t ∧ t≤b*L/N ∧ a*R/N≤π-t ∧ π-t≤b*R/N ∧
      a*L/N≤t₀ ∧ t₀≤b*L/N ∧ a*R/N≤π-t₀ ∧ π-t₀≤b*R/N := by
  obtain ⟨a,b,ha,hb,hAngles⟩ := appendix_angle_bounds hβ
  let A := 1+|(β+1/2)/2|
  have hA : 0<A := by dsimp only [A]; positivity
  refine ⟨a/A,(4/3)*b,div_pos ha hA,by positivity,?_⟩
  intro n i
  let N := (n:ℝ)+1
  let D := shiftedSize β (n+1)
  have hN : 0<N := by dsimp only [N]; positivity
  have hD : 0<D := shiftedSize_pos hβ (Nat.succ_pos n)
  have hD₀ : (3/4)*N≤D := by
    have h := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at h
    exact h
  have hD₁ : D≤A*N := by
    dsimp only [D,A,N,shiftedSize]
    push_cast
    have h := le_abs_self ((β+1/2)/2)
    have H := mul_nonneg (abs_nonneg ((β+1/2)/2)) (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [h,H]
  have hCompareLower {u v : ℝ} (hu : 0≤u) (h : a*u/D≤v) : (a/A)*u/N≤v := by
    refine (show (a/A)*u/N=a*u/(A*N) by field_simp [hA.ne',hN.ne']).le.trans ?_
    exact (div_le_div_of_nonneg_left (mul_nonneg ha.le hu) hD hD₁).trans h
  have hCompareUpper {u v : ℝ} (hu : 0≤u) (h : v≤b*u/D) : v≤((4/3)*b)*u/N := by
    refine (h.trans (div_le_div_of_nonneg_left (mul_nonneg hb.le hu) (by positivity) hD₀)).trans_eq ?_
    field_simp [hN.ne']
  obtain ⟨hL,hU,hL₀,hU₀,hL',hU',hL₀',hU₀'⟩ := hAngles n i
  exact ⟨hCompareLower (by positivity) hL,hCompareUpper (by positivity) hU,
    hCompareLower (Nat.cast_nonneg _) hL',hCompareUpper (Nat.cast_nonneg _) hU',
    hCompareLower (by positivity) hL₀,hCompareUpper (by positivity) hU₀,
    hCompareLower (Nat.cast_nonneg _) hL₀',hCompareUpper (Nat.cast_nonneg _) hU₀'⟩

/-- The cosine nodes have angular separation at least (1/(2m)) for large size. -/
theorem appendix_model_angles_sampling_separation {β : ℝ} (hβ : -1<β) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ i j : Fin (n+1), i≠j →
      let m := (n+1)/2+1
      1/(2*(m:ℝ))≤|modelAngle β i-modelAngle β j| := by
  let δ := (β+1/2)/2
  refine ⟨⌈|δ|⌉₊,?_⟩
  intro n hn i j hne
  let N := (n:ℝ)+1
  let m := (n+1)/2+1
  let D := shiftedSize β (n+1)
  have hD : 0<D := shiftedSize_pos hβ (Nat.succ_pos n)
  have hN : 0<N := by dsimp only [N]; positivity
  have hNm : N≤2*(m:ℝ) := by
    have H : n+1≤2*m := by dsimp only [m]; omega
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,N] using
      (show ((n+1:ℕ):ℝ)≤((2*m:ℕ):ℝ) by exact_mod_cast H)
  have hD' : D≤2*N := by
    have H : |δ|≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    dsimp only [D,N,δ] at H ⊢
    unfold shiftedSize
    push_cast
    linarith only [H,le_abs_self ((β+1/2)/2)]
  have hi : 1≤|(i.val:ℝ)-(j.val:ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have H : (i.val:ℝ)+1≤j.val := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith only [H])]
      linarith only [H]
    · have hNat : j.val+1 ≤ i.val := h
      have H : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast hNat
      rw [abs_of_nonneg (by linarith only [H])]
      linarith only [H]
  have hAngle : |modelAngle β i-modelAngle β j|=|(i.val:ℝ)-(j.val:ℝ)| * π/D := by
    unfold modelAngle
    rw [←sub_div,show (((i.val:ℝ)+1/2)*π-((j.val:ℝ)+1/2)*π)=((i.val:ℝ)-(j.val:ℝ))*π by ring,
      abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hD]
  rw [hAngle]
  calc
    _ ≤ 1/N := div_le_div_of_nonneg_left zero_le_one hN hNm
    _ ≤ π/D := by
      apply (le_div_iff₀ hD).mpr
      rw [one_div,mul_comm,←div_eq_mul_inv]
      exact (div_le_iff₀ hN).mpr (hD'.trans (mul_le_mul_of_nonneg_right (by linarith only [pi_gt_three]) hN.le))
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hi pi_pos.le) hD.le

/-- The shifted cosine map stays above the printed clipping endpoint away from the far angular arc. -/
theorem appendix_cosine_sampling_affine_domain {β : ℝ} (hβ : -1<β) :
    ∃ B > (0:ℝ), ∀ n : ℕ, ∀ t : ℝ,
      let N := (n:ℝ)+1
      let m := (n+1)/2+1
      |t|≤π-B/(m:ℝ) →
      let x := (1-epsilon β n)*cos t+epsilon β n
      (1/2)*(1+cos t)≤1+x ∧ 1+x≤(3/2)*(1+cos t) ∧ 1/N^2≤1+x ∧ x≤1 := by
  let K := |(1/4:ℝ)-β^2|
  let B := π*(1+2*K)
  have hK : 0≤K := abs_nonneg _
  have hB : 0<B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro n t
  let N := (n:ℝ)+1
  let m := (n+1)/2+1
  let e := epsilon β n
  let x := (1-e)*cos t+e
  change (|t|≤π-B/(m:ℝ)) → _
  intro ht
  have hN : 0<N := by dsimp only [N]; positivity
  have hm : 0<(m:ℝ) := by dsimp only [m]; positivity
  have hmN : (m:ℝ)≤N := by
    have h : m≤n+1 := by dsimp only [m]; omega
    simpa only [N,Nat.cast_succ] using (show (m:ℝ)≤((n+1:ℕ):ℝ) by exact_mod_cast h)
  have hπ : |t|≤π := ht.trans (sub_le_self _ (div_nonneg hB.le hm.le))
  let v := π-|t|
  have hv₀ : 0≤v := sub_nonneg.mpr hπ
  have hv₁ : v≤π := sub_le_self _ (abs_nonneg _)
  have hv : B/N≤v := (div_le_div_of_nonneg_left hB.le hm hmN).trans (by dsimp only [v]; linarith only [ht])
  have hv' : (1+2*K)/N≤v/π := by
    apply (le_div_iff₀ pi_pos).mpr
    exact (show ((1+2*K)/N)*π=B/N by dsimp only [B]; ring).le.trans hv
  have hE : |e|≤K/N^2 := by
    rw [show e=epsilon β n from rfl,appendix_epsilon_abs]
    have hL := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at hL
    apply div_le_div_of_nonneg_left hK (sq_pos_of_pos hN)
    have h := pow_le_pow_left₀ (by positivity : 0≤(3/4:ℝ)*N) hL 2
    nlinarith only [h,sq_nonneg N]
  have hV : cos t= -cos v := by
    have H : cos t=cos |t| := by rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
    rw [H,show |t|=π-v by dsimp only [v]; ring,cos_pi_sub]
  have hD : 1+cos t=2*(sin (v/2))^2 := by
    rw [hV]
    have H := cos_two_mul' (v/2)
    rw [show 2*(v/2)=v by ring] at H
    linarith only [H,sin_sq_add_cos_sq (v/2)]
  have hSin : v/π≤sin (v/2) :=
    (show v/π=2/π*(v/2) by ring).le.trans (mul_le_sin (by positivity) (by linarith only [hv₁]))
  have hLower : 2*((1+2*K)/N)^2≤1+cos t := by
    rw [hD]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hv'.trans hSin) 2) (by norm_num)
  have hDen : 2≤(1+cos t)*N^2 := by
    have h := mul_le_mul_of_nonneg_right hLower (sq_nonneg N)
    rw [show 2*((1+2*K)/N)^2*N^2=2*(1+2*K)^2 by field_simp [hN.ne']] at h
    exact (by nlinarith only [hK,sq_nonneg K] : 2≤2*(1+2*K)^2).trans h
  have hComp : 4*K≤(1+cos t)*N^2 := by
    have h := mul_le_mul_of_nonneg_right hLower (sq_nonneg N)
    rw [show 2*((1+2*K)/N)^2*N^2=2*(1+2*K)^2 by field_simp [hN.ne']] at h
    exact (by nlinarith only [hK,sq_nonneg K] : 4*K≤2*(1+2*K)^2).trans h
  have hNeg : |e*(1-cos t)|≤(1+cos t)/2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    have H : 1-cos t≤2 := by linarith only [neg_one_le_cos t]
    calc
      _ ≤ (K/N^2)*2 :=
        mul_le_mul hE H (sub_nonneg.mpr (cos_le_one _)) (div_nonneg hK (sq_nonneg _))
      _ = (2*K)/N^2 := by ring
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hN)).mpr (by nlinarith only [hComp])
  have hEq : 1+x=(1+cos t)+e*(1-cos t) := by dsimp only [x]; ring
  change (1/2)*(1+cos t)≤1+x ∧ 1+x≤(3/2)*(1+cos t) ∧ 1/N^2≤1+x ∧ x≤1
  have h0 : (1/2)*(1+cos t)≤1+x := by
    have h := (abs_le.mp hNeg).1
    linarith only [hEq,h]
  refine ⟨h0,by linarith only [hEq,(abs_le.mp hNeg).2],?_,?_⟩
  · refine ((div_le_iff₀ (sq_pos_of_pos hN)).mpr ?_).trans h0
    nlinarith only [hDen]
  · have hE₀ : 0≤1-e := sub_nonneg.mpr (epsilon_lt_one hβ).le
    have h := mul_le_mul_of_nonneg_left (cos_le_one t) hE₀
    dsimp only [x]
    linarith only [h]

/-- The cosine weights are bounded by the averaged density at the model nodes. -/
theorem appendix_cosine_sampling_weight {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 2≤n+1 → ∀ i : Fin (n+1),
      let m := (n+1)/2+1
      appendixPolynomialWeight hβ i≤C/(m:ℝ)*appendixAngularAverage 1 (β+3/2) m (modelAngle β i) := by
  let b := β+3/2
  have hb : 0<b := by dsimp only [b]; linarith only [hβ]
  obtain ⟨a,A,ha,hA,hAngles⟩ := appendix_angles_by_size hβ
  obtain ⟨c,_,hc,_,hAvg⟩ := appendix_jacobi_weight_average (by norm_num : (-1:ℝ)<1)
    (show -1<b by linarith only [hb])
  obtain ⟨_,D,_,hD,hW⟩ := appendix_cosine_and_canonical_weight_profiles hβ
  let E := c*(a*a^b)
  have hE : 0<E := mul_pos hc (mul_pos ha (rpow_pos_of_pos ha _))
  refine ⟨D/E,div_pos hD hE,?_⟩
  intro n hn i
  let N := (n:ℝ)+1
  let L := ((i.val:ℝ)+1)/N
  let R := (appendixFarIndex i:ℝ)/N
  let t := modelAngle β i
  let m := (n+1)/2+1
  let ν := appendixNodeWeightProfile β n i
  have hN : 0<N := by dsimp only [N]; positivity
  have hm : 2≤m := by dsimp only [m]; omega
  have hm' : 0<(m:ℝ) := by exact_mod_cast zero_lt_two.trans_le hm
  have hMN : (m:ℝ)≤N := by
    have H : m≤n+1 := by dsimp only [m]; omega
    simpa only [N,Nat.cast_succ] using (show (m:ℝ)≤((n+1:ℕ):ℝ) by exact_mod_cast H)
  have hL : 0<L := by dsimp only [L]; positivity
  have hR : 0<R := by
    dsimp only [R]
    exact div_pos (by exact_mod_cast appendixFarIndex_pos i) hN
  obtain ⟨_,_,_,_,hTop,_,hFar,_⟩ := hAngles n i
  have ht₀ : 0≤t := by
    change a*((i.val:ℝ)+1)/N≤t at hTop
    exact (by positivity : 0≤a*((i.val:ℝ)+1)/N).trans hTop
  have htπ : t≤π := by
    have H : 0≤a*(appendixFarIndex i:ℝ)/N := by positivity
    exact sub_nonneg.mp (H.trans hFar)
  have ht := (hAvg m hm t (by rwa [abs_of_nonneg ht₀])).1
  rw [abs_of_nonneg ht₀,rpow_one] at ht
  have h₀ : a*L≤t+1/(m:ℝ) := by
    rw [←mul_div_assoc]
    exact hTop.trans (le_add_of_nonneg_right (by positivity))
  have h₁ : a*R≤π-t+1/(m:ℝ) := by
    rw [←mul_div_assoc]
    exact hFar.trans (le_add_of_nonneg_right (by positivity))
  have hPower := rpow_le_rpow (mul_nonneg ha.le hR.le) h₁ hb.le
  rw [mul_rpow ha.le hR.le] at hPower
  have H : E*(L*R^b)≤appendixAngularAverage 1 b m t := by
    have h := mul_le_mul h₀ hPower (by positivity) ((mul_pos ha hL).le.trans h₀)
    exact ((mul_le_mul_of_nonneg_left h hc.le).trans ht).trans_eq' (by dsimp only [E]; ring)
  have hAux : (E*(m:ℝ))*ν≤appendixAngularAverage 1 b m t := by
    have hν : ν=(1/N)*(L*R^b) := by dsimp only [ν,appendixNodeWeightProfile,L,R,b]; ring
    rw [hν]
    have h := mul_le_mul_of_nonneg_right hMN (show 0≤(1/N)*(L*R^b) by positivity)
    rw [show N*((1/N)*(L*R^b))=L*R^b by field_simp [hN.ne']] at h
    exact ((mul_le_mul_of_nonneg_left h hE.le).trans H).trans_eq' (by ring)
  change appendixPolynomialWeight hβ i≤(D/E)/(m:ℝ)*appendixAngularAverage 1 b m t
  calc
    _ ≤ D*ν := (hW n i).2.1
    _ = ((D/E)/(m:ℝ))*((E*(m:ℝ))*ν) := by field_simp [hE.ne',hm'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hAux (by positivity)

end
end PersymmetricExtremals
