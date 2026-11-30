import PersymmetricExtremals.Jacobi.AppendixNodeError
import PersymmetricExtremals.Jacobi.AppendixPruferFineRemainder

namespace PersymmetricExtremals

open Real Set Finite.CosineModel
noncomputable section

variable {β : ℝ}

theorem appendix_node_error_central (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := shiftedSize β (n+1)
      let t := edgeAngle hβ i
      1≤N → appendixPhaseCutoff β≤N*(π/2) → t≤π/2 →
      |(articleNodes β hβ (n+1)).value i-(shiftedNodes hβ n).value i|≤C*t/N^4 := by
  obtain ⟨A,hA,hR⟩ := appendixPhaseRemainder_central_at_node_bound hβ
  let U := |1/4-β^2|
  let C := A+U^2*π/16+U^2/8
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro hN hcut hcentral
  let N := shiftedSize β (n+1)
  let t := edgeAngle hβ i
  let s := modelAngle β i
  let a := |t-s|
  let Q := |appendixPhaseRemainder hβ n t|
  let e := |epsilon β n|
  have hn : 0<N := zero_lt_one.trans_le hN
  have ht := (edgeAngle_properties hβ i).1
  have h₀ : 0<t := ht.1
  have hQ : Q≤A/N^3 := hR n i hN hcut hcentral
  have ha : a≤U/(2*N^2)*t := edgeAngle_near_error hβ n i
    (hcentral.trans (by linarith only [pi_pos]))
  have he : e=U/(4*N^2) := appendix_epsilon_abs β n
  have h₁ : sin t*(Q/N) ≤ A*t/N^4 := by
    calc
      _ ≤ t*((A/N^3)/N) := mul_le_mul (sin_le h₀.le)
        (div_le_div_of_nonneg_right hQ hn.le) (by positivity) h₀.le
      _ = _ := by field_simp [hn.ne']
  have h₂ : a^2/2≤(U^2*π/16)*t/N^4 := by
    calc
      _ ≤ ((U/(2*N^2))*t)^2/2 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) ha 2) (by norm_num)
      _ = (U^2/(8*N^4))*(t*t) := by
        field_simp [hn.ne']
        ring
      _ ≤ (U^2/(8*N^4))*((π/2)*t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcentral h₀.le) (by positivity)
      _ = _ := by ring
  have h₃ : e*a≤(U^2/8)*t/N^4 := by
    rw [he]
    calc
      _ ≤ (U/(4*N^2))*((U/(2*N^2))*t) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by
        field_simp [hn.ne']
        ring
  calc
    _ ≤ sin t*(Q/N)+a^2/2+e*a := appendix_node_affine_residual hβ i
    _ ≤ A*t/N^4+(U^2*π/16)*t/N^4+(U^2/8)*t/N^4 :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by dsimp only [C]; ring

/-- The sharper estimate (A.11) on the printed range of shifted nodes. -/
theorem appendix_fine_node_error (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      (1/4:ℝ)≤(shiftedNodes hβ n).value i →
      |(articleNodes β hβ (n+1)).value i-(shiftedNodes hβ n).value i|≤
        C*((i.val:ℝ)+1)/((n:ℝ)+1)^5 := by
  obtain ⟨A,hA,hMain⟩ := appendix_node_error hβ
  obtain ⟨B,hB,hCentral⟩ := appendix_node_error_central hβ
  obtain ⟨c,M,hc,hM,hAngles⟩ := appendix_angle_bounds hβ
  let D := appendixPhaseCutoff β
  let K := 2+4*A+8*D/(3*π)
  let C := B*M*(4/3)^5+A*K^3
  have hD : 0≤D := by dsimp [D,appendixPhaseCutoff,appendixPotentialAbsConstant]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n i hz₀
  let k := (n:ℝ)+1
  let N := shiftedSize β (n+1)
  let l := (i.val:ℝ)+1
  let t := edgeAngle hβ i
  let z := (articleNodes β hβ (n+1)).value i
  let z₀ := (shiftedNodes hβ n).value i
  let e := |z-z₀|
  have hk : 0<k := by dsimp [k]; positivity
  have hk₁ : 1≤k := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hl : 1≤l := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hκ : (1:ℝ)≤(appendixFarIndex i:ℝ) := by exact_mod_cast (appendixFarIndex_pos i)
  have hN := shiftedSize_pos hβ (Nat.succ_pos n)
  have hSize : (3/4)*k≤N := by
    have h := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at h
    exact h
  have hRaw : e≤A/k^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
    have hr : k^2*e≤A/(appendixFarIndex i:ℝ) := hMain n i
    have hhi := div_le_div_of_nonneg_left hA.le zero_lt_one hκ
    simpa only [div_one,mul_comm] using hr.trans hhi
  change e≤C*l/k^5
  by_cases hlarge : K≤k
  · have hLarge : 2+4*A+8*D/(3*π)≤k := hlarge
    have hAdd : 0≤8*D/(3*π) := by positivity
    have h₁ : 1≤N := by
      have hL : 2≤k := by linarith only [hLarge,hA,hAdd]
      linarith only [hL,hSize]
    have hcut : D≤N*(π/2) := by
      have H : 8*D/(3*π)≤k := by linarith only [hLarge,hA]
      have H' := (div_le_iff₀ (by positivity : 0<3*π)).mp H
      have H'' := mul_le_mul_of_nonneg_right hSize pi_pos.le
      nlinarith only [H',H'']
    have hErr : e≤1/4 := by
      apply hRaw.trans
      apply (div_le_iff₀ (sq_pos_of_pos hk)).mpr
      have hL : 4*A≤k := by linarith only [hLarge,hAdd]
      have hSq := mul_le_mul_of_nonneg_right hk₁ hk.le
      nlinarith only [hL,hSq]
    have hz : 0≤z := by
      have H := (neg_le_abs (z-z₀)).trans hErr
      change (1/4:ℝ)≤z₀ at hz₀
      linarith only [H,hz₀]
    have ht : t≤π/2 := by
      by_contra h
      have ht' := (edgeAngle_properties hβ i).1
      have H := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0≤π/2) ht'.2.le (lt_of_not_ge h)
      rw [cos_pi_div_two] at H
      have hz' : cos t=z := (edgeAngle_properties hβ i).2
      have H' : cos t<0 := H
      rw [hz'] at H'
      exact (not_lt_of_ge hz) H'
    have htM : t≤M*l/N := (hAngles n i).2.1
    have hn₅ : ((3/4)*k)^5≤N^5 := pow_le_pow_left₀ (by positivity) hSize 5
    have hC : B*M*(4/3)^5≤C := by
      dsimp only [C]
      exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ B*t/N^4 := hCentral n i h₁ hcut ht
      _ ≤ B*(M*l/N)/N^4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htM hB.le) (by positivity)
      _ = (B*M*l)/N^5 := by field_simp [hN.ne']
      _ ≤ (B*M*l)/((3/4)*k)^5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn₅
      _ = (B*M*(4/3)^5)*l/k^5 := by field_simp [hk.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC
        (zero_le_one.trans hl)) (by positivity)
  have hsmall : k≤K := (lt_of_not_ge hlarge).le
  have hCube := pow_le_pow_left₀ hk.le hsmall 3
  have hC : A*K^3≤C := by
    dsimp only [C]
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ A/k^2 := hRaw
    _ = (A*k^3)/k^5 := by field_simp [hk.ne']
    _ ≤ (A*K^3)/k^5 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCube hA.le) (by positivity)
    _ = (A*K^3)*1/k^5 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul hC hl zero_le_one (by positivity)) (by positivity)

end
end PersymmetricExtremals
