import PersymmetricExtremals.Jacobi.AppendixPruferFineBounds

namespace PersymmetricExtremals

open Real Set MeasureTheory
noncomputable section

variable {β : ℝ} {n : ℕ}

private theorem appendixPhaseAmplitudePhaseSlopeDerivative_continuousOn (hβ : -1 < β) (n : ℕ)
    {s : Set ℝ} (hs : s ⊆ Ioo (-π) π) (hP : ∀ x ∈ s, appendixPhaseSpeed hβ n x ≠ 0) :
    ContinuousOn (appendixPhaseAmplitudePhaseSlopeDerivative hβ n) s := by
  let P := appendixPhaseSpeed hβ n
  let V := edgePotential β
  let F := appendixPotentialSlope β
  let G := appendixPotentialCurvature β
  let φ := pruferPhase hβ n
  let N := shiftedSize β (n+1)
  let D (x : ℝ) := F x/N*cos (φ x)^2-V x/N*P x*sin (2*φ x)
  have hN := (shiftedSize_pos hβ (Nat.succ_pos n)).ne'
  have hv : ContinuousOn V s := fun _ hx =>
    (appendixPotential_hasDerivAt β (hs hx)).continuousAt.continuousWithinAt
  have hf : ContinuousOn F s := fun _ hx =>
    (appendixPotentialSlope_hasDerivAt β (hs hx)).continuousAt.continuousWithinAt
  have hp : ContinuousOn P s := fun _ hx =>
    (appendixPhaseSpeed_hasDerivAt hβ n (hs hx)).continuousAt.continuousWithinAt
  have hφ : ContinuousOn φ s := fun _ hx =>
    (pruferPhase_hasDerivAt hβ n (hs hx)).continuousAt.continuousWithinAt
  have hg : ContinuousOn G s := appendixPotentialCurvature_continuousOn β hs
  have hsin : ContinuousOn (fun x => sin (2*φ x)) s :=
    continuous_sin.comp_continuousOn (continuousOn_const.mul hφ)
  have hcos : ContinuousOn (fun x => cos (2*φ x)) s :=
    continuous_cos.comp_continuousOn (continuousOn_const.mul hφ)
  have hd : ContinuousOn D s :=
    ((hf.div_const N).mul ((continuous_cos.comp_continuousOn hφ).pow 2)).sub
      (((hv.div_const N).mul hp).mul hsin)
  have h₁ : ContinuousOn (fun x => G x*N/(P x)^3) s :=
    (hg.mul continuousOn_const).div (hp.pow _) (fun x hx => pow_ne_zero _ (hP x hx))
  have h₂ : ContinuousOn (fun x => 3*F x*N*D x/(P x)^4) s :=
    (((continuousOn_const.mul hf).mul continuousOn_const).mul hd).div (hp.pow _)
      (fun x hx => pow_ne_zero _ (hP x hx))
  have h₃ : ContinuousOn (fun x => 2*V x*F x/(N*(P x)^2)) s :=
    ((continuousOn_const.mul hv).mul hf).div (continuousOn_const.mul (hp.pow _))
      (fun x hx => mul_ne_zero hN (pow_ne_zero _ (hP x hx)))
  have h₄ : ContinuousOn (fun x => 2*(V x)^2*D x/(N*(P x)^3)) s :=
    ((continuousOn_const.mul (hv.pow _)).mul hd).div (continuousOn_const.mul (hp.pow _))
      (fun x hx => mul_ne_zero hN (pow_ne_zero _ (hP x hx)))
  have h₅ : ContinuousOn (fun x => 2*(V x)^2*cos (2*φ x)/(N*P x)) s :=
    ((continuousOn_const.mul (hv.pow _)).mul hcos).div (continuousOn_const.mul hp)
      (fun x hx => mul_ne_zero hN (hP x hx))
  exact (((h₁.sub h₂).add ((h₃.sub h₄).mul hsin))).add h₅

theorem appendixPhaseRemainder_parts_twice (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) π)
    (hP : ∀ x ∈ Icc (0:ℝ) t, appendixPhaseSpeed hβ n x ≠ 0) :
    let N := shiftedSize β (n+1)
    let φ := pruferPhase hβ n
    let η := appendixPhaseAmplitudePhaseSlope hβ n
    let η' := appendixPhaseAmplitudePhaseSlopeDerivative hβ n
    appendixPhaseRemainder hβ n t =
      (appendixPhaseAmplitude hβ n t*sin (2*φ t))/(4*N) +
      (η t*cos (2*φ t)-η 0-(∫ x in 0..t, η' x*cos (2*φ x)))/(8*N) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let φ := pruferPhase hβ n
  let P := appendixPhaseSpeed hβ n
  let η := appendixPhaseAmplitudePhaseSlope hβ n
  let η' := appendixPhaseAmplitudePhaseSlopeDerivative hβ n
  let D := appendixPhaseAmplitudeSlope hβ n
  let F (x : ℝ) := η x*cos (2*φ x)
  have hdom : Icc (0:ℝ) t ⊆ Ioo (-π) π :=
    fun _ hx => ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx.2.trans_lt ht.2⟩
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) :
      HasDerivAt F (η' x*cos (2*φ x)-2*(D x*sin (2*φ x))) x := by
    have hη := appendixPhaseAmplitudePhaseSlope_hasDerivAt hβ n (hdom hx) (hP x hx)
    have hφ : HasDerivAt φ (P x) x := pruferPhase_hasDerivAt hβ n (hdom hx)
    have hc := (hasDerivAt_cos (2*φ x)).comp x (hφ.const_mul 2)
    convert hη.mul hc using 1
    · rfl
    · change _ = η' x*cos (2*φ x)+η x*(-sin (2*φ x)*(2*P x))
      rw [show η x = D x/P x from appendixPhaseAmplitudePhaseSlope_eq hβ n (hP x hx)]
      have hPx : P x≠0 := hP x hx
      rw [show D x/P x*(-sin (2*φ x)*(2*P x)) =
        (D x/P x*P x)*(-2*sin (2*φ x)) by ring, div_mul_cancel₀ _ hPx]
      ring
  have hφ : ContinuousOn φ (Icc (0:ℝ) t) := fun _ hx =>
    (pruferPhase_hasDerivAt hβ n (hdom hx)).continuousAt.continuousWithinAt
  have hη : ContinuousOn η' (Icc (0:ℝ) t) :=
    appendixPhaseAmplitudePhaseSlopeDerivative_continuousOn hβ n hdom hP
  have hD : ContinuousOn D (Icc (0:ℝ) t) :=
    appendixPhaseAmplitudeSlope_continuousOn hβ n hdom hP
  have hI₁ : IntervalIntegrable (fun x => η' x*cos (2*φ x)) volume 0 t :=
    (hη.mul (continuous_cos.comp_continuousOn (continuousOn_const.mul hφ))).intervalIntegrable_of_Icc ht.1
  have hI₂ : IntervalIntegrable (fun x => D x*sin (2*φ x)) volume 0 t :=
    (hD.mul (continuous_sin.comp_continuousOn (continuousOn_const.mul hφ))).intervalIntegrable_of_Icc ht.1
  have hF₀ : F 0=η 0 := by simp [F,φ]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (by simpa only [uIcc_of_le ht.1] using hx))
    (hI₁.sub (hI₂.const_mul 2))
  rw [hF₀,intervalIntegral.integral_sub hI₁ (hI₂.const_mul 2),
    intervalIntegral.integral_const_mul] at hFTC
  rw [appendixPhaseRemainder_parts hβ n ht hP]
  change (appendixPhaseAmplitude hβ n t*sin (2*φ t)-
    (∫ x in 0..t, D x*sin (2*φ x)))/(4*N) =
    (appendixPhaseAmplitude hβ n t*sin (2*φ t))/(4*N)+
    (F t-η 0-(∫ x in 0..t, η' x*cos (2*φ x)))/(8*N)
  have he : F t-η 0-(∫ x in 0..t, η' x*cos (2*φ x)) =
      -2*(∫ x in 0..t, D x*sin (2*φ x)) := by linarith only [hFTC]
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem appendixPhaseRemainder_central_at_node_bound (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ i : Fin (n+1),
      let N := shiftedSize β (n+1)
      let t := edgeAngle hβ i
      1≤N → appendixPhaseCutoff β≤N*(π/2) → t≤π/2 →
      |appendixPhaseRemainder hβ n t|≤C/N^3 := by
  obtain ⟨A,B,hA,hB,hBound⟩ := appendixPhaseAmplitudePhaseSlope_central_bounds hβ
  let C := (2*A+B*(π/2))/8
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n i
  dsimp only
  intro hN hcut hc
  let t := edgeAngle hβ i
  let N := shiftedSize β (n+1)
  let φ := pruferPhase hβ n
  let η := appendixPhaseAmplitudePhaseSlope hβ n
  let η' := appendixPhaseAmplitudePhaseSlopeDerivative hβ n
  let F (x : ℝ) := η' x*cos (2*φ x)
  have hn : 0<N := zero_lt_one.trans_le hN
  have ht : t ∈ Ico (0:ℝ) π := ⟨(edgeAngle_properties hβ i).1.1.le,(edgeAngle_properties hβ i).1.2⟩
  have hX (x : ℝ) (hx : x∈Icc (0:ℝ) t) : x∈Icc (0:ℝ) (π/2) := ⟨hx.1,hx.2.trans hc⟩
  have hdom : Icc (0:ℝ) t ⊆ Ioo (-π) π :=
    fun _ hx => ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx.2.trans_lt ht.2⟩
  have hcut' (x : ℝ) (hx : x∈Icc (0:ℝ) t) : appendixPhaseCutoff β≤N*(π-x) := by
    exact hcut.trans (mul_le_mul_of_nonneg_left (by linarith only [(hX x hx).2]) hn.le)
  have hP (x : ℝ) (hx : x∈Icc (0:ℝ) t) : appendixPhaseSpeed hβ n x ≠ 0 :=
    ((by positivity : 0<N/2).trans_le
      (appendixPhaseCutoff_le_speed hβ n ⟨hx.1,(hdom hx).2⟩ (hcut' x hx)).1).ne'
  have hη (x : ℝ) (hx : x∈Icc (0:ℝ) t) : |η x|≤A/N^2 :=
    (hBound n x (hX x hx) hN (hcut' x hx)).1
  have hη' (x : ℝ) (hx : x∈Icc (0:ℝ) t) : |η' x|≤B/N^2 :=
    (hBound n x (hX x hx) hN (hcut' x hx)).2
  have hF : ContinuousOn F (Icc (0:ℝ) t) := by
    have hf : ContinuousOn φ (Icc (0:ℝ) t) := fun _ hx =>
      (pruferPhase_hasDerivAt hβ n (hdom hx)).continuousAt.continuousWithinAt
    exact (appendixPhaseAmplitudePhaseSlopeDerivative_continuousOn hβ n hdom hP).mul
      (continuous_cos.comp_continuousOn (continuousOn_const.mul hf))
  have hI : |(∫ x in 0..t, F x)| ≤ (B/N^2)*(π/2) := by
    calc
      _ ≤ ∫ x in 0..t, |F x| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _ in 0..t, B/N^2 := by
        apply intervalIntegral.integral_mono_on ht.1
          ((hF.intervalIntegrable_of_Icc ht.1).abs) intervalIntegrable_const
        intro x hx
        dsimp only [F,Function.comp_apply]
        rw [abs_mul]
        calc
          _ ≤ (B/N^2)*1 := mul_le_mul (hη' x hx) (abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      _ = (B/N^2)*t := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have ht' : t ∈ Icc (0:ℝ) t := ⟨ht.1,le_rfl⟩
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) t := ⟨le_rfl,ht.1⟩
  have hb : |η t*cos (2*φ t)|≤A/N^2 := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul (hη t ht') (abs_cos_le_one _)
      (abs_nonneg _) (show 0≤A/N^2 by positivity)
  rw [appendixPhaseRemainder_parts_twice hβ n ht hP]
  change |(appendixPhaseAmplitude hβ n t*sin (2*φ t))/(4*N)+
    (η t*cos (2*φ t)-η 0-(∫ x in 0..t, F x))/(8*N)|≤C/N^3
  rw [show sin (2*φ t)=0 from appendixPhase_sin_double_at_node hβ i,
    mul_zero,zero_div,zero_add,abs_div,abs_of_pos (show 0<8*N by positivity)]
  have hsum : |η t*cos (2*φ t)-η 0-(∫ x in 0..t, F x)|≤
      A/N^2+A/N^2+(B/N^2)*(π/2) :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hb (hη 0 h₀))) hI)
  have hEq : (A/N^2+A/N^2+(B/N^2)*(π/2))/(8*N) = C/N^3 := by
    dsimp only [C]
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring
  exact (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq hEq

end
end PersymmetricExtremals
