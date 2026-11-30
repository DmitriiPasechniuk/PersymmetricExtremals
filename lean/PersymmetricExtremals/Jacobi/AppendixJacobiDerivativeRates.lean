import PersymmetricExtremals.Jacobi.AppendixJacobiDerivative

namespace PersymmetricExtremals

open Real Set Polynomial
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- Endpoint factors for the Jacobi angles, in the normalization
that appears in the reciprocal derivative. -/
theorem appendix_half_angle_factors (hβ : -1 < β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let k := (n:ℝ)+1
      let L := (i.val:ℝ)+1
      let R := (appendixFarIndex i:ℝ)
      let t := edgeAngle hβ i
      c*L/k≤sin (t/2) ∧ sin (t/2)≤C*L/k ∧
      c*R/k≤cos (t/2) ∧ cos (t/2)≤C*R/k := by
  obtain ⟨a,b,ha,hb,hAngles⟩ := appendix_angle_bounds hβ
  let M := 1+|(β+1/2)/2|
  let c := a/(π*M)
  let C := 2*b/3
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨c,C,by dsimp [c]; positivity,by dsimp [C]; positivity,?_⟩
  intro n i
  dsimp only
  let N := shiftedSize β (n+1)
  let k := (n:ℝ)+1
  let L := (i.val:ℝ)+1
  let R := (appendixFarIndex i:ℝ)
  let t := edgeAngle hβ i
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hk : 0<k := by dsimp [k]; positivity
  have hlo : (3/4)*k≤N := by
    have h := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at h
    exact h
  have hhi : N≤M*k := by
    dsimp [N,M,k,shiftedSize]
    push_cast
    have h₁ := le_abs_self ((β+1/2)/2)
    have h₂ := mul_nonneg (abs_nonneg ((β+1/2)/2)) (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [h₁,h₂]
  have ht := (edgeAngle_properties hβ i).1
  have hslo : t/π≤sin (t/2) := by
    have H := mul_le_sin (x := t/2) (by linarith only [ht.1]) (by linarith only [ht.2])
    convert H using 1
    ring
  have hshi : sin (t/2)≤t/2 := sin_le (by linarith only [ht.1])
  have hclo : (π-t)/π≤cos (t/2) := by
    have H := mul_le_sin (x := π/2-t/2) (by linarith only [ht.2]) (by linarith only [ht.1])
    rw [sin_pi_div_two_sub,show 2/π*(π/2-t/2)=(π-t)/π by ring] at H
    exact H
  have hchi : cos (t/2)≤(π-t)/2 := by
    rw [← sin_pi_div_two_sub]
    convert sin_le (show 0≤π/2-t/2 by linarith only [ht.2]) using 1
    ring
  have hLo {x r : ℝ} (hr : 0≤r) (h : a*r/N≤x) : c*r/k≤x/π := by
    calc
      _ = (a*r/(M*k))/π := by dsimp only [c]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ (a*r/N)/π := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg ha.le hr) hN hhi) pi_pos.le
      _ ≤ _ := div_le_div_of_nonneg_right h pi_pos.le
  have hHi {x r : ℝ} (hr : 0≤r) (h : x≤b*r/N) : x/2≤C*r/k := by
    calc
      _ ≤ (b*r/N)/2 := div_le_div_of_nonneg_right h (by norm_num)
      _ ≤ (b*r/((3/4)*k))/2 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg hb.le hr) (by positivity) hlo) (by norm_num)
      _ = _ := by dsimp only [C]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  obtain ⟨ht₁,ht₂,_,_,hπ₁,hπ₂,_,_⟩ := hAngles n i
  have hL : 0≤L := by dsimp [L]; positivity
  have hR : 0≤R := Nat.cast_nonneg _
  exact ⟨(hLo hL ht₁).trans hslo,hshi.trans (hHi hL ht₂),
    (hLo hR hπ₁).trans hclo,hchi.trans (hHi hR hπ₂)⟩

/-- The factor `N√E` in the reciprocal derivative scales like the
square root of the printed chain size. -/
theorem appendix_derivative_amplitude_scale (hβ : -1 < β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let k := (n:ℝ)+1
      let N := shiftedSize β (n+1)
      let E := appendixEdgeEnergy β n (edgeAngle hβ i)
      c*sqrt k≤N*sqrt E ∧ N*sqrt E≤C*sqrt k := by
  let D := angleErrorConstant β
  let a := exp (-D)*(2/(3*π))
  let B := exp D*(2/π)
  let M := 1+|(β+1/2)/2|
  have ha : 0<a := by dsimp [a]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨(3/4)*sqrt a,M*sqrt B,by positivity,by positivity,?_⟩
  intro n i
  dsimp only
  let k := (n:ℝ)+1
  let N := shiftedSize β (n+1)
  let E := appendixEdgeEnergy β n (edgeAngle hβ i)
  let F := (Jacobi.endpointBinomial (-1/2) (n+1))^2
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hk : 0<k := by dsimp [k]; positivity
  have hk₁ : 1≤k := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hlo : (3/4)*k≤N := by
    have h := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at h
    exact h
  have hhi : N≤M*k := by
    dsimp [N,M,k,shiftedSize]
    push_cast
    have h₁ := le_abs_self ((β+1/2)/2)
    have h₂ := mul_nonneg (abs_nonneg ((β+1/2)/2)) (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [h₁,h₂]
  have ⟨hF₁,hF₂⟩ := Jacobi.half_endpoint_square_bounds (n+1)
  push_cast at hF₁ hF₂
  have hF₃ : (2/(3*π))/k≤F := by
    calc
      _ = (2/π)/(3*k) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ (2/π)/(2*k+1) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [hk₁])
      _ ≤ _ := hF₁
  have hF₄ : F≤(2/π)/k := by
    calc
      _ ≤ (4/π)/(2*k+1) := hF₂
      _ ≤ (4/π)/(2*k) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_add_of_nonneg_right zero_le_one)
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have ⟨hE₁,hE₂⟩ := appendixEdgeEnergy_at_node_comparable hβ i
  rw [appendixEdgeEnergy_initial] at hE₁ hE₂
  have hEL : a/k≤E := by
    calc
      _ = exp (-D)*((2/(3*π))/k) := by dsimp only [a]; ring
      _ ≤ exp (-D)*F := mul_le_mul_of_nonneg_left hF₃ (exp_pos _).le
      _ ≤ _ := hE₁
  have hEU : E≤B/k := by
    calc
      _ ≤ exp D*F := hE₂
      _ ≤ exp D*((2/π)/k) := mul_le_mul_of_nonneg_left hF₄ (exp_pos _).le
      _ = _ := by dsimp only [B]; ring
  have hS : 0<sqrt k := sqrt_pos.mpr hk
  have hEq : k/sqrt k=sqrt k := by
    apply (div_eq_iff hS.ne').mpr
    nlinarith only [sq_sqrt hk.le]
  constructor
  · calc
      _ = ((3/4)*sqrt a)*(k/sqrt k) := by rw [hEq]
      _ = ((3/4)*k)*(sqrt a/sqrt k) := by ring
      _ = ((3/4)*k)*sqrt (a/k) := by rw [sqrt_div ha.le]
      _ ≤ _ := mul_le_mul hlo (sqrt_le_sqrt hEL) (sqrt_nonneg _) hN.le
  · calc
      _ ≤ (M*k)*sqrt (B/k) := mul_le_mul hhi (sqrt_le_sqrt hEU) (sqrt_nonneg _) (by positivity)
      _ = (M*k)*(sqrt B/sqrt k) := by rw [sqrt_div hB.le]
      _ = (M*sqrt B)*(k/sqrt k) := by ring
      _ = _ := by rw [hEq]

/-- The printed weight envelope `νₖ`, with printed size `n+1`. -/
def appendixNodeWeightProfile (β : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  let k := (n:ℝ)+1
  (1/k)*(((i.val:ℝ)+1)/k)*(((appendixFarIndex i:ℝ)/k)^(β+3/2))

theorem appendixNodeWeightProfile_pos (β : ℝ) (n : ℕ) (i : Fin (n+1)) :
    0<appendixNodeWeightProfile β n i := by
  have hR : (0:ℝ)<(appendixFarIndex i:ℝ) := by exact_mod_cast appendixFarIndex_pos i
  unfold appendixNodeWeightProfile
  positivity

theorem appendix_reciprocal_derivative_profile (hβ : -1 < β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1),
      let k := (n:ℝ)+1
      let z := (articleNodes β hβ (n+1)).value i
      let v := |(Jacobi.classical (-1/2) β (n+1)).derivative.eval z|⁻¹
      let ν := appendixNodeWeightProfile β n i
      c*sqrt k*ν≤v ∧ v≤C*sqrt k*ν := by
  obtain ⟨c,C,hc,hC,hAngle⟩ := appendix_half_angle_factors hβ
  obtain ⟨a,b,ha,hb,hAmp⟩ := appendix_derivative_amplitude_scale hβ
  let q := β+3/2
  let L := 2*c*c^q
  let U := 2*C*C^q
  have hq : 0≤q := by dsimp [q]; linarith only [hβ]
  have hL : 0<L := by dsimp [L]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  refine ⟨L/b,U/a,div_pos hL hb,div_pos hU ha,?_⟩
  intro n i
  dsimp only
  let t := edgeAngle hβ i
  let k := (n:ℝ)+1
  let s := sqrt k
  let N := shiftedSize β (n+1)
  let G := N*sqrt (appendixEdgeEnergy β n t)
  let x := ((i.val:ℝ)+1)/k
  let y := (appendixFarIndex i:ℝ)/k
  let ν := appendixNodeWeightProfile β n i
  let f := 2*sin (t/2)*(cos (t/2))^q
  have hk : 0<k := by dsimp [k]; positivity
  have hs : 0<s := sqrt_pos.mpr hk
  have hx : 0<x := by dsimp [x]; positivity
  have hy : 0<y := by
    have h : (0:ℝ)<(appendixFarIndex i:ℝ) := by exact_mod_cast appendixFarIndex_pos i
    exact div_pos h hk
  obtain ⟨hl,hu,hyl,hyu⟩ := hAngle n i
  have hl' : c*x≤sin (t/2) := by simpa only [x,mul_div_assoc] using hl
  have hu' : sin (t/2)≤C*x := by simpa only [x,mul_div_assoc] using hu
  have hyl' : c*y≤cos (t/2) := by simpa only [y,mul_div_assoc] using hyl
  have hyu' : cos (t/2)≤C*y := by simpa only [y,mul_div_assoc] using hyu
  have hcos : 0≤cos (t/2) := (mul_nonneg hc.le hy.le).trans hyl'
  have hlow : c^q*y^q≤(cos (t/2))^q := by
    have h := rpow_le_rpow (mul_nonneg hc.le hy.le) hyl' hq
    rwa [mul_rpow hc.le hy.le] at h
  have hhigh : (cos (t/2))^q≤C^q*y^q := by
    have h := rpow_le_rpow hcos hyu' hq
    rwa [mul_rpow hC.le hy.le] at h
  have hf : L*(x*y^q)≤f := by
    have hsin : 0≤sin (t/2) := (mul_nonneg hc.le hx.le).trans hl'
    have h := mul_le_mul hl' hlow (by positivity) hsin
    have H := mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ) by norm_num)
    dsimp only [L,f]
    nlinarith only [H]
  have hf' : f≤U*(x*y^q) := by
    have h := mul_le_mul hu' hhigh (rpow_nonneg hcos _) (mul_nonneg hC.le hx.le)
    have H := mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ) by norm_num)
    dsimp only [U,f]
    nlinarith only [H]
  have hfp : 0<f := (mul_pos hL (mul_pos hx (rpow_pos_of_pos hy _))).trans_le hf
  have hν : ν=(x*y^q)/k := by dsimp [ν,appendixNodeWeightProfile]; ring
  have hs₂ : s^2=k := sq_sqrt hk.le
  have hsK : s/k=1/s := by
    rw [← hs₂,pow_two]
    field_simp [hs.ne']
  obtain ⟨hG,hG'⟩ := hAmp n i
  have hGp : 0<G := (mul_pos ha hs).trans_le hG
  rw [appendixJacobiDerivative_inverse_at_node hβ i]
  change (L/b)*s*ν≤f/G ∧ f/G≤(U/a)*s*ν
  constructor
  · calc
      _ = (L*(x*y^q))/(b*s) := by
        rw [hν]
        have hE : (L/b)*s*((x*y^q)/k)=(L/b)*(x*y^q)*(s/k) := by ring
        rw [hE,hsK]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ ≤ f/(b*s) := div_le_div_of_nonneg_right hf (mul_nonneg hb.le hs.le)
      _ ≤ _ := div_le_div_of_nonneg_left hfp.le hGp hG'
  · calc
      _ ≤ f/(a*s) := div_le_div_of_nonneg_left hfp.le (mul_pos ha hs) hG
      _ ≤ (U*(x*y^q))/(a*s) := div_le_div_of_nonneg_right hf' (mul_nonneg ha.le hs.le)
      _ = _ := by
        rw [hν]
        have hE : (U/a)*s*((x*y^q)/k)=(U/a)*(x*y^q)*(s/k) := by ring
        rw [hE,hsK]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring

end
end PersymmetricExtremals
