import PersymmetricExtremals.Jacobi.FirstEdge

namespace PersymmetricExtremals

open Real Set
noncomputable section

theorem farEdgeSqrtRatio_bound {β : ℝ} (hβ : -1 < β) (n : ℕ) {i : Fin (n+1)}
    (hi : 2*π/3 < edgeAngle hβ i) :
    sqrt (edgeResolventSpectrum hβ (n+1) i.val / edgeResolventSpectrum hβ (n+1) 0)
      ≤ edgeAngle hβ (0 : Fin (n+1)) := by
  let t := edgeAngle hβ i
  have ht := (edgeAngle_properties hβ i).1
  have hsin : 1/2 ≤ sin (t/2) := by
    have h := mul_le_sin (show 0 ≤ t/2 from div_nonneg ht.1.le (by norm_num))
      (show t/2 ≤ π/2 by linarith [ht.2])
    have h' : t/π ≤ sin (t/2) := by
      convert h using 1
      ring
    have h'' := (le_div_iff₀ pi_pos).2 (show (1/2:ℝ)*π ≤ t by linarith [hi,pi_pos])
    exact h''.trans h'
  have h0 := (edgeAngle_properties hβ (0:Fin (n+1))).1.1
  rw [edgeResolvent_sqrt_ratio hβ n i]
  apply (div_le_iff₀ (by linarith : 0 < sin (t/2))).mpr
  exact (sin_le (show 0 ≤ edgeAngle hβ (0:Fin (n+1))/2 by positivity)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hsin h0.le])

theorem farEdgeRatio_steps {β : ℝ} (hβ : -1 < β) (n : ℕ) {i : Fin (n+1)}
    (hi : 2*π/3 < edgeAngle hβ i)
    (hr : angleErrorConstant β / shiftedSize β (n+1) ≤ π/3) :
    1 ≤ modelAngle β i ∧
    sqrt (edgeResolventSpectrum hβ (n+1) i.val / edgeResolventSpectrum hβ (n+1) 0)
        ≤ edgeAngle hβ (0 : Fin (n+1)) ∧
    1/(2*(i.val:ℝ)+1) ≤ modelAngle β (0:Fin (n+1)) := by
  have hmodel : 1 ≤ modelAngle β i := by
    have h := (le_abs_self _).trans ((edgeAngle_global_error hβ n i).trans hr)
    linarith [pi_gt_three]
  refine ⟨hmodel, farEdgeSqrtRatio_bound hβ n hi, ?_⟩
  rw [← modelAngle_ratio hβ n i]
  exact div_le_self (div_nonneg (mul_nonneg (by positivity) pi_pos.le)
    (shiftedSize_pos hβ (Nat.succ_pos n)).le) hmodel

theorem farEdgeRatio_bounds {β : ℝ} (hβ : -1 < β) (n : ℕ) {i : Fin (n+1)}
    (hi : 2*π/3 < edgeAngle hβ i)
    (hr : angleErrorConstant β / shiftedSize β (n+1) ≤ π/3) :
    sqrt (edgeResolventSpectrum hβ (n+1) i.val / edgeResolventSpectrum hβ (n+1) 0)
        ≤ edgeAngle hβ (0 : Fin (n+1)) ∧
    1/(2*(i.val:ℝ)+1) ≤ modelAngle β (0:Fin (n+1)) :=
  (farEdgeRatio_steps hβ n hi hr).2

theorem edgeSpectrum_ratio_refinement {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n k : ℕ,
      |sqrt (edgeResolventSpectrum hβ (n+1) k / edgeResolventSpectrum hβ (n+1) 0)
          - 1/(2*(k:ℝ)+1)| ≤ C/((n+1:ℕ):ℝ) := by
  let L := firstAngleConstant β
  let E := angleErrorConstant β
  let M := π^2*L/24 + (4/3)*|(1/4:ℝ)-β^2| + (L+π/2) + 3*E/π
  let C := (4/3:ℝ)*M+1
  have hL : 0 < L := firstAngleConstant_pos β
  have hE : 0 ≤ E := angleErrorConstant_nonneg β
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun n k => ?_⟩
  let s : ℝ := (n+1 : ℕ)
  let r := shiftedSize β (n+1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have hr' : (3/4:ℝ)*s ≤ r := shiftedSize_lower hβ (Nat.succ_pos n)
  have hr₀ : (3/4:ℝ) ≤ r := by
    have hs₁ : (1:ℝ) ≤ s := by dsimp [s]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    linarith
  by_cases hk : k < n+1
  · let i : Fin (n+1) := ⟨k,hk⟩
    let u := sqrt (edgeResolventSpectrum hβ (n+1) k / edgeResolventSpectrum hβ (n+1) 0)
    let v := 1/(2*(k:ℝ)+1)
    have hu₀ : 0 ≤ u := sqrt_nonneg _
    have hv₀ : 0 ≤ v := by dsimp [v]; positivity
    have hv₁ : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h : |u-v| ≤ M/r := by
      by_cases hi : edgeAngle hβ i ≤ 2*π/3
      · have ha := (edgeAngle_properties hβ (0:Fin (n+1))).1.1
        have hb := (edgeAngle_properties hβ i).1
        have hq := edgeRatio_near hβ n hi
        have ht : (π/24)*edgeAngle hβ (0:Fin (n+1))*edgeAngle hβ i ≤ (π^2*L/24)/r := by
          have h := mul_le_mul (firstAngle_bound hβ n) hb.2.le hb.1.le
            (div_nonneg hL.le hr.le)
          have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ π/24)
          convert hh using 1 <;> ring
        have hz : |(1/4:ℝ)-β^2|/r^2 ≤ ((4/3)*|(1/4:ℝ)-β^2|)/r := by
          rw [show |(1/4:ℝ)-β^2|/r^2 = (|(1/4:ℝ)-β^2|/r)/r by
            rw [div_div, ← pow_two r]]
          apply div_le_div_of_nonneg_right _ hr.le
          exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hr₀).trans_eq (by ring)
        have hSum := hq.trans (add_le_add ht hz)
        apply hSum.trans
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hr.le
        dsimp [M]
        nlinarith only [hL.le, pi_pos, div_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)) hE) pi_pos.le]
      · by_cases hsmall : E/r ≤ π/3
        · obtain ⟨hu,hv⟩ := farEdgeRatio_bounds hβ n (lt_of_not_ge hi) hsmall
          have hc : modelAngle β (0:Fin (n+1)) = (π/2)/r := by
            unfold modelAngle
            simp [r, mul_comm, div_eq_mul_inv]
          change v ≤ _ at hv
          rw [hc] at hv
          have htriangle : |u-v| ≤ u+v := by
            simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hu₀, abs_of_nonneg hv₀] using
              abs_sub_le u 0 v
          exact htriangle.trans (by
            have h1 := hu.trans (firstAngle_bound hβ n)
            have h2 := add_le_add h1 hv
            rw [← add_div] at h2
            exact h2.trans (div_le_div_of_nonneg_right (by
              dsimp [M]
              nlinarith only [div_nonneg (mul_nonneg (sq_nonneg π) hL.le) (by norm_num : 0 ≤ (24:ℝ)),
                mul_nonneg (by norm_num : 0≤(4/3:ℝ)) (abs_nonneg ((1/4:ℝ)-β^2)),
                div_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)) hE) pi_pos.le]) hr.le))
        · have hsmall' : r ≤ 3*E/π := by
            apply (le_div_iff₀ pi_pos).mpr
            have h0 := (lt_div_iff₀ hr).mp (lt_of_not_ge hsmall)
            linarith
          have hu : u ≤ 1 := by
            change sqrt (edgeResolventSpectrum hβ (n+1) i.val /
              edgeResolventSpectrum hβ (n+1) 0) ≤ 1
            rw [edgeResolvent_sqrt_ratio hβ n i]
            apply (div_le_one (halfAngle_sin_pos hβ n i)).mpr
            have h₀ := (edgeAngle_properties hβ (0:Fin (n+1))).1
            have hi₀ := (edgeAngle_properties hβ i).1
            apply strictMonoOn_sin.monotoneOn
            · constructor <;> linarith [h₀.1,h₀.2,pi_pos]
            · constructor <;> linarith [hi₀.1,hi₀.2,pi_pos]
            · linarith [(edgeAngle_strictMono hβ (n+1)).monotone (Fin.zero_le i)]
          have hb : |u-v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact hb.trans ((le_div_iff₀ hr).mpr (by
            rw [one_mul]
            exact hsmall'.trans (le_add_of_nonneg_left (by positivity))))
    have hsc : M/r ≤ ((4/3:ℝ)*M)/s := by
      apply (div_le_div_of_nonneg_left hM (mul_pos (by norm_num) hs) hr').trans_eq
      field_simp [hs.ne']
    exact h.trans (hsc.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le))
  · rw [edgeResolventSpectrum, dite_eq_right hk, zero_div, sqrt_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*(k:ℝ)+1))]
    have hk' : s ≤ (k:ℝ) := by dsimp only [s]; exact_mod_cast (Nat.le_of_not_lt hk)
    exact (one_div_le_one_div_of_le hs (by linarith)).trans
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hs.le)

end
end PersymmetricExtremals
