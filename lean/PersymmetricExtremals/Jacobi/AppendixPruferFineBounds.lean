import PersymmetricExtremals.Jacobi.AppendixPruferFineJets
import Mathlib.Topology.Order.Compact

namespace PersymmetricExtremals

open Real Set
noncomputable section

variable {β : ℝ} {n : ℕ}

theorem appendixPotentialCurvature_continuousOn (β : ℝ) {s : Set ℝ}
    (hs : s ⊆ Ioo (-π) π) : ContinuousOn (appendixPotentialCurvature β) s := by
  have hc (x : ℝ) (hx : x ∈ s) : cos (x/2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith only [(hs hx).1],by linarith only [(hs hx).2]⟩).ne'
  unfold appendixPotentialCurvature
  simp only [← one_div]
  apply continuousOn_const.mul
  apply ContinuousOn.add
  · exact continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _ (hc x hx))
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    exact fun x hx => pow_ne_zero _ (hc x hx)

theorem appendixPotential_central_bounds (β : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ Icc (0:ℝ) (π/2),
      |edgePotential β x|≤B ∧ |appendixPotentialSlope β x|≤B ∧
      |appendixPotentialCurvature β x|≤B := by
  let I := Icc (0:ℝ) (π/2)
  let V := edgePotential β
  let F := appendixPotentialSlope β
  let G := appendixPotentialCurvature β
  let v (x : ℝ) := |V x| +|F x| +|G x|
  have hdom (x : ℝ) (hx : x ∈ I) : x ∈ Ioo (-π) π :=
    ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx.2.trans_lt (by linarith only [pi_pos])⟩
  have hv : ContinuousOn V I := fun x hx =>
    (appendixPotential_hasDerivAt β (hdom x hx)).continuousAt.continuousWithinAt
  have hf : ContinuousOn F I := fun x hx =>
    (appendixPotentialSlope_hasDerivAt β (hdom x hx)).continuousAt.continuousWithinAt
  have hg : ContinuousOn G I :=
    appendixPotentialCurvature_continuousOn β (fun _ hx => hdom _ hx)
  have hc : ContinuousOn v I :=
    ((continuous_abs.comp_continuousOn hv).add (continuous_abs.comp_continuousOn hf)).add
      (continuous_abs.comp_continuousOn hg)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro x hx
  have hb : v x ≤ max 1 B := (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  dsimp only [v] at hb
  exact ⟨by linarith only [hb,abs_nonneg (F x),abs_nonneg (G x)],
    by linarith only [hb,abs_nonneg (V x),abs_nonneg (G x)],
    by linarith only [hb,abs_nonneg (V x),abs_nonneg (F x)]⟩

private theorem scaled_inverse_powers {N P : ℝ} (hN : 1≤N) (hP : N/2≤P) :
    N/P^3≤8/N^2 ∧ N/P^4≤16/N^2 ∧
    1/(N*P^2)≤4/N^2 ∧ 1/(N*P^3)≤8/N^2 ∧ 1/(N*P)≤2/N^2 := by
  have hn : 0<N := zero_lt_one.trans_le hN
  have hp : 0<P := (by positivity : 0<N/2).trans_le hP
  have hq (j : ℕ) : (N/2)^j≤P^j := pow_le_pow_left₀ (by positivity) hP j
  have hN₁ : N^2≤N^3 := by
    have H := mul_le_mul_of_nonneg_left hN (sq_nonneg N)
    nlinarith only [H]
  have hN₂ : N^2≤N^4 := by
    have hSq : 1≤N^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hN 2
    have H := mul_le_mul_of_nonneg_left hSq (sq_nonneg N)
    nlinarith only [H]
  have hh₁ : N/P^3≤N/(N/2)^3 :=
    div_le_div_of_nonneg_left hn.le (by positivity) (hq 3)
  have hh₂ : N/P^4≤N/(N/2)^4 :=
    div_le_div_of_nonneg_left hn.le (by positivity) (hq 4)
  have hh₃ : 1/(N*P^2)≤1/(N*(N/2)^2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (hq 2) hn.le)
  have hh₄ : 1/(N*P^3)≤1/(N*(N/2)^3) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (hq 3) hn.le)
  have hh₅ : 1/(N*P)≤1/(N*(N/2)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hP hn.le)
  refine ⟨hh₁.trans_eq ?_,hh₂.trans ?_,hh₃.trans ?_,hh₄.trans ?_,hh₅.trans_eq ?_⟩
  · field_simp [hn.ne']
    ring
  · calc
      _ = 16/N^3 := by
        field_simp [hn.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hN₁
  · calc
      _ = 4/N^3 := by
        field_simp [hn.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hN₁
  · calc
      _ = 8/N^4 := by
        field_simp [hn.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hN₂
  · field_simp [hn.ne']

theorem appendixPhaseAmplitudePhaseSlope_central_bounds (hβ : -1 < β) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) (π/2),
      let N := shiftedSize β (n+1)
      1 ≤ N → appendixPhaseCutoff β ≤ N*(π-t) →
      |appendixPhaseAmplitudePhaseSlope hβ n t| ≤ B/N^2 ∧
      |appendixPhaseAmplitudePhaseSlopeDerivative hβ n t| ≤ C/N^2 := by
  obtain ⟨B,hB,hBound⟩ := appendixPotential_central_bounds β
  have hb : 0<B := zero_lt_one.trans_le hB
  let L := 8*B+4*B^2
  let M := 8*B+156*B^2+48*B^3
  refine ⟨L,M,by dsimp [L]; positivity,by dsimp [M]; positivity,?_⟩
  intro n t ht
  dsimp only
  intro hN hcut
  let N := shiftedSize β (n+1)
  let P := appendixPhaseSpeed hβ n t
  let V := edgePotential β t
  let F := appendixPotentialSlope β t
  let G := appendixPotentialCurvature β t
  let φ := pruferPhase hβ n t
  let D := F/N*cos φ^2-V/N*P*sin (2*φ)
  have hn : 0<N := zero_lt_one.trans_le hN
  have hdom : t ∈ Ico (0:ℝ) π := ⟨ht.1,ht.2.trans_lt (by linarith only [pi_pos])⟩
  obtain ⟨hPl,hPu⟩ := appendixPhaseCutoff_le_speed hβ n hdom hcut
  have hPl' : N/2≤P := hPl
  have hPu' : P≤2*N := hPu
  have hp : 0<P := (by positivity : 0<N/2).trans_le hPl'
  obtain ⟨hv,hf,hg⟩ := hBound t ht
  have hV : |V|≤B := hv
  have hF : |F|≤B := hf
  have hG : |G|≤B := hg
  have hV₂ : V^2≤B^2 := by
    rw [← sq_abs V]
    exact pow_le_pow_left₀ (abs_nonneg _) hV 2
  have hp₀ : P/N ≤ 2 := (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hPu')
  have hD : |D|≤3*B := by
    have h₁ : |F/N*cos φ^2| ≤ B := by
      rw [abs_mul (F/N),abs_of_nonneg (sq_nonneg (cos φ)),abs_div,abs_of_pos hn]
      calc
        _ ≤ (B/N)*1 := mul_le_mul (div_le_div_of_nonneg_right hF hn.le)
          (cos_sq_le_one _) (sq_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact (div_le_iff₀ hn).mpr
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN hb.le)
    have h₂ : |V/N*P*sin (2*φ)|≤2*B := by
      rw [abs_mul,abs_mul,abs_div,abs_of_pos hn,abs_of_pos hp]
      calc
        _ ≤ (|V| /N*P)*1 := mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
        _ = |V| *(P/N) := by ring
        _ ≤ B*2 := mul_le_mul hV hp₀ (by positivity) hb.le
        _ = 2*B := by ring
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  obtain ⟨g₁,g₂,g₃,g₄,g₅⟩ := scaled_inverse_powers hN hPl'
  have t₁ : |F*N/P^3|≤(8*B)/N^2 := by
    rw [show F*N/P^3=F*(N/P^3) by ring,abs_mul,abs_of_nonneg (show 0≤N/P^3 by positivity)]
    exact (mul_le_mul hF g₁ (by positivity) hb.le).trans_eq (by ring)
  have t₂ : |(V^2/(N*P^2))*sin (2*φ)|≤(4*B^2)/N^2 := by
    rw [abs_mul,abs_of_nonneg (show 0≤V^2/(N*P^2) by positivity),
      show V^2/(N*P^2)=V^2*(1/(N*P^2)) by ring]
    calc
      _ ≤ (B^2*(4/N^2))*1 := mul_le_mul (mul_le_mul hV₂ g₃ (by positivity) (sq_nonneg _))
        (abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have s₁ : |G*N/P^3|≤(8*B)/N^2 := by
    rw [show G*N/P^3=G*(N/P^3) by ring,abs_mul,abs_of_nonneg (show 0≤N/P^3 by positivity)]
    exact (mul_le_mul hG g₁ (by positivity) hb.le).trans_eq (by ring)
  have s₂ : |3*F*N*D/P^4|≤(144*B^2)/N^2 := by
    rw [show 3*F*N*D/P^4=(3*(F*D))*(N/P^4) by ring,
      abs_mul,abs_of_nonneg (show 0≤N/P^4 by positivity),abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_mul]
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul hF hD (abs_nonneg _) hb.le) (by norm_num))
      g₂ (by positivity) (by positivity)).trans_eq (by ring)
  have s₃ : |2*V*F/(N*P^2)|≤(8*B^2)/N^2 := by
    rw [show 2*V*F/(N*P^2)=(2*(V*F))*(1/(N*P^2)) by ring,
      abs_mul,abs_of_nonneg (show 0≤1/(N*P^2) by positivity),abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul]
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul hV hF (abs_nonneg _) hb.le) (by norm_num))
      g₃ (by positivity) (by positivity)).trans_eq (by ring)
  have s₄ : |2*V^2*D/(N*P^3)|≤(48*B^3)/N^2 := by
    rw [show 2*V^2*D/(N*P^3)=(2*(V^2*D))*(1/(N*P^3)) by ring,
      abs_mul,abs_of_nonneg (show 0≤1/(N*P^3) by positivity),abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul,abs_of_nonneg (sq_nonneg V)]
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul hV₂ hD (abs_nonneg _) (sq_nonneg _)) (by norm_num))
      g₄ (by positivity) (by positivity)).trans_eq (by ring)
  have s₅ : |2*V^2*cos (2*φ)/(N*P)|≤(4*B^2)/N^2 := by
    rw [show 2*V^2*cos (2*φ)/(N*P)=(2*(V^2*cos (2*φ)))*(1/(N*P)) by ring,
      abs_mul,abs_of_nonneg (show 0≤1/(N*P) by positivity),abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul,abs_of_nonneg (sq_nonneg V)]
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul hV₂ (abs_cos_le_one _) (abs_nonneg _) (sq_nonneg _))
        (by norm_num)) g₅ (by positivity) (by positivity)).trans_eq (by ring)
  constructor
  · change |F*N/P^3+(V^2/(N*P^2))*sin (2*φ)|≤L/N^2
    exact (abs_add_le _ _).trans ((add_le_add t₁ t₂).trans_eq (by dsimp only [L]; ring))
  change |G*N/P^3-3*F*N*D/P^4+
    (2*V*F/(N*P^2)-2*V^2*D/(N*P^3))*sin (2*φ)+
    2*V^2*cos (2*φ)/(N*P)|≤M/N^2
  have hosc : |(2*V*F/(N*P^2)-2*V^2*D/(N*P^3))*sin (2*φ)|≤
      (8*B^2)/N^2+(48*B^3)/N^2 := by
    rw [abs_mul]
    calc
      _ ≤ |2*V*F/(N*P^2)-2*V^2*D/(N*P^3)| *1 :=
        mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact (abs_sub _ _).trans (add_le_add s₃ s₄)
  calc
    _ ≤ (|G*N/P^3-3*F*N*D/P^4| +
      |(2*V*F/(N*P^2)-2*V^2*D/(N*P^3))*sin (2*φ)|)+
      |2*V^2*cos (2*φ)/(N*P)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((8*B)/N^2+(144*B^2)/N^2)+((8*B^2)/N^2+(48*B^3)/N^2)+(4*B^2)/N^2 :=
      add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add s₁ s₂)) hosc) s₅
    _ = _ := by dsimp only [M]; ring

end
end PersymmetricExtremals
