import PersymmetricExtremals.Jacobi.EdgeRatios

namespace PersymmetricExtremals

open Real Set
open scoped BigOperators
noncomputable section

def firstAngleErrorConstant (β : ℝ) : ℝ :=
  |1/4-β^2| *firstAngleConstant β/2 +
    angleErrorConstant β*(3*firstAngleConstant β/(2*π))^2

def firstSineErrorConstant (β : ℝ) : ℝ :=
  firstAngleConstant β^3/48 + firstAngleErrorConstant β/2

theorem firstAngle_precise {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    |shiftedSize β (n+1) * edgeAngle hβ (0 : Fin (n+1)) - π/2| ≤
      firstAngleErrorConstant β / shiftedSize β (n+1)^2 := by
  let r := shiftedSize β (n+1)
  let t := edgeAngle hβ (0 : Fin (n+1))
  let c := modelAngle β (0 : Fin (n+1))
  let L := firstAngleConstant β
  let E := angleErrorConstant β
  let R := 3*L/(2*π)
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have hE : 0 ≤ E := angleErrorConstant_nonneg β
  have hL : 0 < L := firstAngleConstant_pos β
  have ht : t ≤ L/r := firstAngle_bound hβ n
  have hc : r*c = π/2 := by
    dsimp [c, modelAngle]
    norm_num only [Fin.val_zero, Nat.cast_zero, zero_add]
    change r*((1/2:ℝ)*π/r) = _
    field_simp [hr.ne']
  change |r*t-π/2| ≤ _
  rw [← hc, ← mul_sub, abs_mul, abs_of_pos hr]
  by_cases h : t ≤ 2*π/3
  · have hnear : |t-c| ≤ |(1/4:ℝ)-β^2|/(2*r^2)*t := edgeAngle_near_error hβ n 0 h
    have hprod := mul_le_mul_of_nonneg_left
      (hnear.trans (mul_le_mul_of_nonneg_left ht (by positivity))) hr.le
    have he : r * (|(1/4:ℝ)-β^2|/(2*r^2)*(L/r)) = (|(1/4:ℝ)-β^2| *L/2)/r^2 := by
      field_simp [hr.ne']
    rw [he] at hprod
    exact hprod.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hE (sq_nonneg R))) (sq_nonneg r))
  · have hsmall : r ≤ R := by
      apply (le_div_iff₀ (by positivity)).mpr
      have htr := (le_div_iff₀ hr).mp ht
      have hs := mul_lt_mul_of_pos_right (lt_of_not_ge h) hr
      linarith
    have hglob : |t-c| ≤ E/r := edgeAngle_global_error hβ n 0
    have hprod : r*|t-c| ≤ E := by
      calc
        _ ≤ r*(E/r) := mul_le_mul_of_nonneg_left hglob hr.le
        _ = E := by field_simp [hr.ne']
    apply hprod.trans
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hsmall 2) hE
    exact he.trans (le_add_of_nonneg_left (by positivity))

theorem firstSine_precise {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    |shiftedSize β (n+1) * sin (edgeAngle hβ (0 : Fin (n+1))/2) - π/4| ≤
      firstSineErrorConstant β / shiftedSize β (n+1)^2 := by
  let r := shiftedSize β (n+1)
  let t := edgeAngle hβ (0 : Fin (n+1))
  let L := firstAngleConstant β
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have ht : 0 < t := (edgeAngle_properties hβ (0 : Fin (n+1))).1.1
  have hEuler := firstAngle_precise hβ n
  have htL : t ≤ L/r := firstAngle_bound hβ n
  have hs : |sin (t/2)-t/2| ≤ (t/2)^3/6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (sin_le (by positivity)))]
    linarith [sin_ge_sub_cube (show 0 ≤ t/2 by positivity)]
  have htemp := mul_le_mul_of_nonneg_left hs hr.le
  have hT : r*|sin (t/2)-t/2| ≤ (L^3/48)/r^2 := by
    refine htemp.trans ?_
    calc
      _ ≤ r*((L/r/2)^3/6) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by norm_num)) hr.le
      _ = _ := by field_simp [hr.ne'] ; ring
  have hPhase :
      |r*(t/2)-π/4| ≤ (firstAngleErrorConstant β/2)/r^2 := by
    have he : r*(t/2)-π/4 = (r*t-π/2)/2 := by ring
    rw [he, abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact (div_le_div_of_nonneg_right hEuler (by norm_num)).trans_eq (by ring)
  calc
    _ = |r*(sin (t/2)-t/2) + (r*(t/2)-π/4)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos hr]
      exact (add_le_add hT hPhase).trans_eq (by dsimp [firstSineErrorConstant, L, r]; ring))

theorem firstAngle_sine_sq_lower {β : ℝ} (hβ : -1 < β) (n : ℕ)
    (J : closedFiber β hβ (n+1)) :
    (1/2:ℝ) ≤ (shiftedSize β (n+1) * sin (edgeAngle hβ (0:Fin (n+1))/2))^2 := by
  let z := (articleNodes β hβ (n+1)).value 0
  let r := shiftedSize β (n+1)
  have hden : 0 < 1-z := sub_pos.mpr (articleNodes_interval hβ (0:Fin (n+1))).2
  have hsum : 1/(1-z) ≤ J.val.green.trace := by
    rw [closedFiber_trace_sum hβ J]
    exact Finset.single_le_sum
      (fun i _ => (one_div_pos.mpr (sub_pos.mpr (articleNodes_interval hβ i).2)).le)
      (Finset.mem_univ (0:Fin (n+1)))
  have h := (div_le_iff₀ hden).mp hsum
  have htr : J.val.green.trace ≤ r^2 := by
    rw [closedFiber_shiftedSize_sq hβ J]
    linarith [sq_nonneg (β+1/2)]
  have he := h.trans (mul_le_mul_of_nonneg_right htr hden.le)
  change 1 ≤ r^2 * (1 - (articleNodes β hβ (n+1)).value 0) at he
  rw [one_sub_node_half_angle hβ] at he
  change (1/2:ℝ) ≤ (r * sin (edgeAngle hβ (0:Fin (n+1))/2))^2
  nlinarith only [he]

theorem edgeFirstSpectrum_refinement {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ J : closedFiber β hβ (n+1),
      |edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1 - normalizedTrace J.val| ≤
        C / ((n+1:ℕ):ℝ)^2 := by
  let L := firstAngleConstant β
  let A := firstSineErrorConstant β
  let q := (β+1/2)^2/4
  let K := 2*A*(π/4+L/2)
  have hL : 0 < L := firstAngleConstant_pos β
  have hE := angleErrorConstant_nonneg β
  have hA : 0 ≤ A := by
    change 0 ≤ L^3/48 + (|1/4-β^2| * L/2 +
      angleErrorConstant β*(3*L/(2*π))^2)/2
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  refine ⟨K+q+1, by linarith, fun n J => ?_⟩
  let r := shiftedSize β (n+1)
  let t := edgeAngle hβ (0:Fin (n+1))
  let a := r*sin (t/2)
  let p := π/4
  let s : ℝ := (n+1:ℕ)
  let H := p^2/a^2
  have hr : 0 < r := shiftedSize_pos hβ (Nat.succ_pos n)
  have hs : 0 < s := by dsimp [s]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hsin : 0 < sin (t/2) := halfAngle_sin_pos hβ n _
  have ha : 0 < a := mul_pos hr hsin
  have hlow : 1/2 ≤ a^2 := firstAngle_sine_sq_lower hβ n J
  have hhigh : a ≤ L/2 := by
    have ht : t ≤ L/r := firstAngle_bound hβ n
    have h := (le_div_iff₀ hr).mp ht
    have h' := mul_le_mul_of_nonneg_left (sin_le (show 0 ≤ t/2 from
      div_nonneg (edgeAngle_properties hβ (0:Fin (n+1))).1.1.le (by norm_num))) hr.le
    dsimp [a]
    linarith
  have he : |a - p| ≤ A/r^2 := firstSine_precise hβ n
  have hH : |H-1| ≤ K/r^2 := by
    rw [show H-1 = (a-p)*(-(p+a))/a^2 by dsimp [H]; field_simp [ha.ne']; ring]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (add_pos hp ha).le, abs_of_nonneg (sq_nonneg a)]
    have hP : p+a ≤ π/4+L/2 := by dsimp [p]; linarith only [hhigh]
    have hB := mul_le_mul he hP (add_pos hp ha).le
      (div_nonneg hA (sq_nonneg r))
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    have hM := mul_le_mul_of_nonneg_left hlow (div_nonneg hK (sq_nonneg r))
    change _ ≤ K/r^2 * a^2
    refine hB.trans_eq ?_ |>.trans hM
    dsimp [K]
    ring
  have hγ : edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1 = (r/s)^2*H := by
    have h := edgeResolvent_sin_formula hβ (0:Fin (n+1))
    simp only [Fin.val_zero] at h
    rw [h]
    dsimp [edgeEigenvalue, H, p, a, s, t]
    norm_num only [Nat.cast_one]
    field_simp [hs.ne', hr.ne', hsin.ne', pi_ne_zero] ; ring
  have htr : J.val.green.trace = r^2-q := by
    have h := closedFiber_shiftedSize_sq hβ J
    dsimp [r,q]
    linarith
  have hadj : edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1 - normalizedTrace J.val =
      (r/s)^2*(H-1) + q/s^2 := by
    rw [hγ, normalizedTrace, htr]
    change (r/s)^2*H - (r^2-q)/s^2 = _
    ring
  rw [hadj]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (div_nonneg hq (sq_nonneg _))]
  have h := mul_le_mul_of_nonneg_left hH (sq_nonneg (r/s))
  have hAlg : (r/s)^2*(K/r^2) = K/s^2 := by field_simp [hr.ne', hs.ne']
  rw [hAlg] at h
  rw [add_div, add_div]
  exact (add_le_add h (le_refl _)).trans (le_add_of_nonneg_right (div_nonneg zero_le_one (sq_nonneg s)))

theorem edgeFirstSpectrum_identity {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1 =
      π^2/(16*((n+1:ℕ):ℝ)^2*sin (edgeAngle hβ (0:Fin (n+1))/2)^2) := by
  have h := edgeResolvent_sin_formula hβ (0:Fin (n+1))
  simp only [Fin.val_zero] at h
  rw [h]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  have hs := (halfAngle_sin_pos hβ n (0:Fin (n+1))).ne'
  norm_num only [edgeEigenvalue, Nat.cast_one]
  field_simp [hn, hs, pi_ne_zero]
  ring

theorem edgeFirstSpectrum_size_comparison {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ _ : closedFiber β hβ (n+1),
      |edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1 -
        (shiftedSize β (n+1)/((n+1:ℕ):ℝ))^2| ≤ C/((n+1:ℕ):ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := edgeFirstSpectrum_refinement hβ
  let q := (β+1/2)^2/4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  refine ⟨C+q, add_pos_of_pos_of_nonneg hC hq, fun n J => ?_⟩
  let s : ℝ := (n+1:ℕ)
  let r := shiftedSize β (n+1)
  have htr : J.val.green.trace = r^2-q := by
    have ht := closedFiber_shiftedSize_sq hβ J
    dsimp [r,q]
    linarith only [ht]
  have hm : normalizedTrace J.val-(r/s)^2 = -(q/s^2) := by
    rw [normalizedTrace,htr]
    change (r^2-q)/s^2-(r/s)^2 = _
    ring
  have habs : |normalizedTrace J.val-(r/s)^2| = q/s^2 := by
    rw [hm, abs_neg, abs_of_nonneg (div_nonneg hq (sq_nonneg _))]
  have hsum := (abs_sub_le (edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1)
    (normalizedTrace J.val) ((r/s)^2)).trans (add_le_add (h n J) habs.le)
  simpa only [add_div] using hsum

theorem edgeFirstSpectrum_relative_size {β : ℝ} (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ _ : closedFiber β hβ (n+1),
      |(edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1) /
        (shiftedSize β (n+1)/((n+1:ℕ):ℝ))^2 - 1| ≤ C/((n+1:ℕ):ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := edgeFirstSpectrum_size_comparison hβ
  refine ⟨(16/9)*C, by positivity, fun n J => ?_⟩
  let s : ℝ := (n+1:ℕ)
  let r := shiftedSize β (n+1)
  let S := (r/s)^2
  let a := edgeResolventSpectrum hβ (n+1) 0 / edgeEigenvalue 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hR : (3/4:ℝ) ≤ r/s := (le_div_iff₀ hs).mpr (shiftedSize_lower hβ (Nat.succ_pos n))
  have hS : (9/16:ℝ) ≤ S := by
    simpa only [show (3/4:ℝ)^2 = 9/16 by norm_num] using
      pow_le_pow_left₀ (by norm_num : 0 ≤ (3/4:ℝ)) hR 2
  have hpos : 0 < S := (by norm_num : (0:ℝ) < 9/16).trans_le hS
  change |a/S-1| ≤ (16/9)*C/s^2
  rw [show a/S-1 = (a-S)/S by rw [sub_div, div_self hpos.ne'],
    abs_div, abs_of_pos hpos]
  calc
    _ ≤ (C/s^2)/S := div_le_div_of_nonneg_right (h n J) hpos.le
    _ ≤ (C/s^2)/(9/16) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hS
    _ = _ := by ring

end
end PersymmetricExtremals
