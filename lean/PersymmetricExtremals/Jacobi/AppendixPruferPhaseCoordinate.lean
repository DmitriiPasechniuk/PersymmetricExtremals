import PersymmetricExtremals.Jacobi.AppendixPruferFineBounds
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

namespace PersymmetricExtremals

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {β : ℝ}

theorem appendix_prufer_phase_drift (hβ : -1 < β) (n : ℕ) {t : ℝ}
    (ht : t∈Ico (0:ℝ) π) :
    let N := shiftedSize β (n+1)
    let V := edgePotential β
    let φ := pruferPhase hβ n
    HasDerivAt φ (N+V t/(2*N)+(V t/(2*N))*cos (2*φ t)) t ∧
    (1/(2*N))*(∫ x in 0..t, V x) = ((1/4-β^2)/(4*N))*tan (t/2) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let V := edgePotential β
  let φ := pruferPhase hβ n
  let A := (1/4-β^2)/2
  have ht' : t∈Ioo (-π) π := ⟨(neg_lt_zero.mpr pi_pos).trans_le ht.1,ht.2⟩
  constructor
  · convert pruferPhase_hasDerivAt hβ n ht' using 1
    rw [cos_two_mul]
    ring
  let f (x : ℝ) := A*tan (x/2)
  have hdom (x : ℝ) (hx : x∈Icc (0:ℝ) t) : x∈Ioo (-π) π :=
    ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx.2.trans_lt ht.2⟩
  have hD (x : ℝ) (hx : x∈Icc (0:ℝ) t) : HasDerivAt f (V x) x := by
    have hcos : 0<cos (x/2) :=
      cos_pos_of_mem_Ioo ⟨by linarith only [(hdom x hx).1],by linarith only [(hdom x hx).2]⟩
    have H := ((hasDerivAt_tan hcos.ne').comp x ((hasDerivAt_id x).div_const 2)).const_mul A
    convert H using 1
    · rfl
    · dsimp [V,edgePotential,A]
      ring
  have hV : ContinuousOn V (Icc (0:ℝ) t) := fun x hx =>
    (appendixPotential_hasDerivAt β (hdom x hx)).continuousAt.continuousWithinAt
  have h₀ : f 0=0 := by simp [f]
  have hInt : (∫ x in 0..t, V x)=f t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hD x (by simpa only [uIcc_of_le ht.1] using hx))
      (hV.intervalIntegrable_of_Icc ht.1),h₀,sub_zero]
  rw [hInt]
  dsimp only [f,A,N]
  ring

theorem appendix_prufer_sector_amplitude (hβ : -1 < β) (n : ℕ) {t : ℝ}
    (ht : t∈Ico (0:ℝ) π) (hcut : appendixPhaseCutoff β≤shiftedSize β (n+1)*(π-t)) :
    let N := shiftedSize β (n+1)
    let u := π-t
    let P := appendixPhaseSpeed hβ n t
    N/2≤P ∧ P≤2*N ∧
    |appendixPhaseAmplitude hβ n t|≤(2*appendixPotentialAbsConstant β)/(N*u^2) ∧
    |appendixPhaseAmplitudeSlope hβ n t/P|≤(2*appendixPhaseAmplitudeSlopeConstant β)/(N^2*u^3) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let u := π-t
  let P := appendixPhaseSpeed hβ n t
  let A := appendixPotentialAbsConstant β
  let K := appendixPhaseAmplitudeSlopeConstant β
  have hn : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hu : 0<u := sub_pos.mpr ht.2
  obtain ⟨hl,hh⟩ := appendixPhaseCutoff_le_speed hβ n ht hcut
  have hpl : N/2≤P := hl
  have hp : 0<P := (by positivity : 0<N/2).trans_le hpl
  refine ⟨hl,hh,?_,?_⟩
  · change |edgePotential β t/P|≤(2*A)/(N*u^2)
    rw [abs_div,abs_of_pos hp]
    calc
      _ ≤ (A/u^2)/P := div_le_div_of_nonneg_right (appendixPotential_abs_le β ht) hp.le
      _ ≤ (A/u^2)/(N/2) := div_le_div_of_nonneg_left
        (by dsimp [A,appendixPotentialAbsConstant]; positivity) (by positivity) hpl
      _ = _ := by field_simp [hn.ne',hu.ne']
  · change |appendixPhaseAmplitudeSlope hβ n t/P|≤(2*K)/(N^2*u^3)
    rw [abs_div,abs_of_pos hp]
    calc
      _ ≤ (K/(N*u^3))/P := div_le_div_of_nonneg_right
        (appendixPhaseAmplitudeSlope_abs_le hβ n ht hcut) hp.le
      _ ≤ (K/(N*u^3))/(N/2) := div_le_div_of_nonneg_left
        (by dsimp [K,appendixPhaseAmplitudeSlopeConstant,appendixPotentialSlopeAbsConstant]; positivity)
        (by positivity) hpl
      _ = _ := by field_simp [hn.ne',hu.ne']

/-- Change of variables from the physical angle to the phase on the sector. -/
theorem appendixPhase_remainder_in_phase_coordinate (hβ : -1 < β) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) π)
    (hcut : appendixPhaseCutoff β≤shiftedSize β (n+1)*(π-t)) :
    let N := shiftedSize β (n+1)
    let φ := pruferPhase hβ n
    ∃ χ : ℝ → ℝ,
      ContinuousOn χ (Icc 0 (φ t)) ∧
      (∀ x ∈ Icc 0 t, χ (φ x)=appendixPhaseAmplitude hβ n x) ∧
      (∀ x ∈ Icc 0 t, HasDerivAt χ
        (appendixPhaseAmplitudeSlope hβ n x/appendixPhaseSpeed hβ n x) (φ x)) ∧
      (∀ x ∈ Icc 0 t, HasDerivAt (deriv χ)
        (appendixPhaseAmplitudePhaseSlopeDerivative hβ n x/appendixPhaseSpeed hβ n x) (φ x)) ∧
      appendixPhaseRemainder hβ n t =
        (1/(2*N))*(∫ y in 0..(φ t), χ y*cos (2*y)) := by
  classical
  dsimp only
  let N := shiftedSize β (n+1)
  let φ := pruferPhase hβ n
  let P := appendixPhaseSpeed hβ n
  let A := appendixPhaseAmplitude hβ n
  let I := Icc (0:ℝ) t
  let U := Ioo (-π) π ∩ P ⁻¹' Ioi 0
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hIU : I⊆U := by
    intro x hx
    have hx₀ : x∈Ico (0:ℝ) π := ⟨hx.1,hx.2.trans_lt ht.2⟩
    have hx₁ : appendixPhaseCutoff β≤N*(π-x) :=
      hcut.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) hN.le)
    exact ⟨⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,hx₀.2⟩,
      (by positivity : 0<N/2).trans_le (appendixPhaseCutoff_le_speed hβ n hx₀ hx₁).1⟩
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (isOpen_Ioo.mem_nhds hx.1)
      ((appendixPhaseSpeed_hasDerivAt hβ n hx.1).continuousAt (Ioi_mem_nhds hx.2))
  obtain ⟨δ,hδ,hδU⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_cthickening_subset_open hU hIU
  let S := Icc (-δ) (t+δ)
  let T := φ '' S
  have hIS (x : ℝ) (hx : x∈I) : x∈Ioo (-δ) (t+δ) :=
    ⟨by linarith only [hδ,hx.1],by linarith only [hδ,hx.2]⟩
  have hSU : S⊆U := by
    intro x hx
    apply hδU
    by_cases hx₀ : x<0
    · apply Metric.mem_cthickening_of_dist_le x (0:ℝ) δ I ⟨le_rfl,ht.1⟩
      rw [Real.dist_eq,sub_zero,abs_of_neg hx₀]
      linarith only [hx.1]
    by_cases hxt : t<x
    · apply Metric.mem_cthickening_of_dist_le x t δ I ⟨ht.1,le_rfl⟩
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hxt)]
      linarith only [hx.2]
    exact Metric.self_subset_cthickening _ ⟨le_of_not_gt hx₀,le_of_not_gt hxt⟩
  have hdom (x : ℝ) (hx : x∈S) : x∈Ioo (-π) π := (hSU hx).1
  have hP (x : ℝ) (hx : x∈S) : 0<P x := (hSU hx).2
  have hD (x : ℝ) (hx : x∈S) : HasDerivAt φ (P x) x := pruferPhase_hasDerivAt hβ n (hdom x hx)
  have hC : ContinuousOn φ S := fun _ hx => (hD _ hx).continuousAt.continuousWithinAt
  have hS : IsCompact S := isCompact_Icc
  have hm : StrictMonoOn φ S := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hC
    intro x hx
    have hx' := interior_subset hx
    rw [(hD x hx').deriv]
    exact hP x hx'
  have hZero : φ 0=0 := pruferPhase_zero hβ n
  have hImage : T=Icc (φ (-δ)) (φ (t+δ)) := by
    unfold T S
    exact hC.image_Icc_of_monotoneOn (by linarith only [hδ,ht.1]) hm.monotoneOn
  have hSmallImage : φ '' I=Icc 0 (φ t) := by
    have hSI : I⊆S := fun x hx => Ioo_subset_Icc_self (hIS x hx)
    rw [(hC.mono hSI).image_Icc_of_monotoneOn ht.1 (hm.monotoneOn.mono hSI),hZero]
  let e : S ≃ T := Equiv.Set.imageOfInjOn φ S hm.injOn
  have he : Continuous e := by
    have H : Continuous (S.domRestrict φ) := continuousOn_iff_continuous_domRestrict.mp hC
    change Continuous (fun x : S => (⟨φ x,mem_image_of_mem φ x.property⟩ : T))
    exact H.subtype_mk (fun x : S => mem_image_of_mem φ x.property)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let H : S ≃ₜ T := Continuous.homeoOfEquivCompactToT2 he
  let ψ (y : ℝ) : ℝ := if hy : y∈T then (H.symm ⟨y,hy⟩).val else 0
  have hψ : ContinuousOn ψ T := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (continuous_subtype_val.comp H.symm.continuous).congr
    intro y
    change (H.symm y).val=ψ y.val
    rw [show ψ y.val=(H.symm y).val by simp [ψ,y.property]]
  have hψS (y : ℝ) (hy : y∈T) : ψ y∈S := by
    rw [show ψ y=(H.symm ⟨y,hy⟩).val by simp [ψ,hy]]
    exact (H.symm ⟨y,hy⟩).property
  have hLeft (x : ℝ) (hx : x∈S) : ψ (φ x)=x := by
    have Hx : φ x∈T := mem_image_of_mem _ hx
    rw [show ψ (φ x)=(H.symm ⟨φ x,Hx⟩).val by simp [ψ,Hx]]
    exact congrArg Subtype.val (H.symm_apply_apply (⟨x,hx⟩ : S))
  have hRight (y : ℝ) (hy : y∈T) : φ (ψ y)=y := by
    rw [show ψ y=(H.symm ⟨y,hy⟩).val by simp [ψ,hy]]
    exact congrArg Subtype.val (H.apply_symm_apply (⟨y,hy⟩ : T))
  let χ := A ∘ ψ
  have hA : ContinuousOn A S := fun x hx =>
    (appendixPhaseAmplitude_hasDerivAt hβ n (hdom x hx) (hP x hx).ne').continuousAt.continuousWithinAt
  have hChi : ContinuousOn χ T := hA.comp hψ hψS
  have hComp (x : ℝ) (hx : x∈S) : χ (φ x)=A x := by
    change A (ψ (φ x))=A x
    rw [hLeft x hx]
  have hOpen (x : ℝ) (hx : x∈Ioo (-δ) (t+δ)) : φ x∈Ioo (φ (-δ)) (φ (t+δ)) := by
    have hx' : x∈S := ⟨hx.1.le,hx.2.le⟩
    have h₀ : -δ∈S := ⟨le_rfl,hx.1.le.trans hx.2.le⟩
    have h₁ : t+δ∈S := ⟨hx.1.le.trans hx.2.le,le_rfl⟩
    exact ⟨hm h₀ hx' hx.1,hm hx' h₁ hx.2⟩
  have hInvD (x : ℝ) (hx : x∈Ioo (-δ) (t+δ)) : HasDerivAt ψ (P x)⁻¹ (φ x) := by
    have hx' : x∈S := ⟨hx.1.le,hx.2.le⟩
    have hNear : T∈𝓝 (φ x) := hImage.symm ▸ Icc_mem_nhds (hOpen x hx).1 (hOpen x hx).2
    have hCψ := (hψ (φ x) (mem_image_of_mem _ hx')).continuousAt hNear
    have hDψ : HasDerivAt φ (P x) (ψ (φ x)) := by
      rw [hLeft x hx']
      exact hD x hx'
    exact HasDerivAt.of_local_left_inverse hCψ hDψ (hP x hx').ne'
      (by filter_upwards [hNear] with y hy; exact hRight y hy)
  have hFirst (x : ℝ) (hx : x∈Ioo (-δ) (t+δ)) : HasDerivAt χ
      (appendixPhaseAmplitudeSlope hβ n x/P x) (φ x) := by
    have hx' : x∈S := ⟨hx.1.le,hx.2.le⟩
    have hAx := appendixPhaseAmplitude_hasDerivAt hβ n (hdom x hx') (hP x hx').ne'
    have hAx' : HasDerivAt A (appendixPhaseAmplitudeSlope hβ n x) (ψ (φ x)) :=
      by rw [hLeft x hx']; exact hAx
    simpa only [div_eq_mul_inv] using hAx'.comp (φ x) (hInvD x hx)
  have hSI : I⊆S := fun x hx => Ioo_subset_Icc_self (hIS x hx)
  have hTI : φ '' I⊆T := Set.image_mono hSI
  refine ⟨χ,hSmallImage ▸ hChi.mono hTI,fun x hx => hComp x (hSI hx),
    fun x hx => hFirst x (hIS x hx),?_,?_⟩
  · intro x hxI
    have hx := hIS x hxI
    have hx' := hSI hxI
    let η := appendixPhaseAmplitudePhaseSlope hβ n
    have hη : HasDerivAt η (appendixPhaseAmplitudePhaseSlopeDerivative hβ n x) (ψ (φ x)) := by
      rw [hLeft x hx']
      exact appendixPhaseAmplitudePhaseSlope_hasDerivAt hβ n (hdom x hx') (hP x hx').ne'
    have hEq : (η ∘ ψ) =ᶠ[𝓝 (φ x)] deriv χ := by
      filter_upwards [Ioo_mem_nhds (hOpen x hx).1 (hOpen x hx).2] with y hy
      have hy' : y∈T := hImage.symm ▸ Ioo_subset_Icc_self hy
      have hψy : ψ y∈S := hψS y hy'
      have hI : ψ y∈Ioo (-δ) (t+δ) := by
        refine ⟨lt_of_le_of_ne hψy.1 ?_,lt_of_le_of_ne hψy.2 ?_⟩
        · intro hz
          have hz' : φ (-δ)=y := by simpa only [← hz] using hRight y hy'
          exact hy.1.ne hz'
        · intro hz
          have hz' : φ (t+δ)=y := by simpa only [hz] using hRight y hy'
          exact hy.2.ne hz'.symm
      have hd := (hFirst (ψ y) hI).deriv
      rw [hRight y hy'] at hd
      exact (appendixPhaseAmplitudePhaseSlope_eq hβ n (hP _ hψy).ne').trans hd.symm
    have hD' := (hη.comp (φ x) (hInvD x hx)).congr_of_eventuallyEq hEq.symm
    simpa only [div_eq_mul_inv] using hD'
  · let g (y : ℝ) := χ y*cos (2*y)
    have hG : ContinuousOn g T := hChi.mul (by fun_prop)
    have hPcont : ContinuousOn P S := fun x hx =>
      (appendixPhaseSpeed_hasDerivAt hβ n (hdom x hx)).continuousAt.continuousWithinAt
    have hIntegral := intervalIntegral.integral_comp_mul_deriv'
      (a := 0) (b := t) (f := φ) (f' := P) (g := g)
      (fun x hx => hD x (hSI (by simpa only [uIcc_of_le ht.1] using hx)))
      (by simpa only [uIcc_of_le ht.1] using hPcont.mono hSI)
      (by simpa only [uIcc_of_le ht.1] using hG.mono hTI)
    rw [hZero] at hIntegral
    rw [appendixPhaseRemainder_integral hβ n ht,← hIntegral]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x∈S := hSI (by simpa only [uIcc_of_le ht.1] using hx)
    change edgePotential β x*cos (2*φ x)=χ (φ x)*cos (2*φ x)*P x
    rw [hComp x hx']
    change _=(edgePotential β x/P x)*cos (2*φ x)*P x
    rw [mul_right_comm,div_mul_cancel₀ _ (hP x hx').ne']

theorem appendix_prufer_central_phase_derivatives (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) (π/2),
      let N := shiftedSize β (n+1)
      let Φ := pruferPhase hβ n
      1≤N → appendixPhaseCutoff β≤N*(π/2) →
      ∃ χ : ℝ → ℝ,
        (∀ x ∈ Icc 0 t, χ (Φ x)=appendixPhaseAmplitude hβ n x ∧ |χ (Φ x)|≤C/N) ∧
        ∀ x ∈ Icc 0 t,
          HasDerivAt χ (appendixPhaseAmplitudePhaseSlope hβ n x) (Φ x) ∧
          |deriv χ (Φ x)|≤C/N^2 ∧
          HasDerivAt (deriv χ)
            (appendixPhaseAmplitudePhaseSlopeDerivative hβ n x/appendixPhaseSpeed hβ n x) (Φ x) ∧
          |deriv (deriv χ) (Φ x)|≤C/N^3 := by
  obtain ⟨A,hA,hPotential⟩ := appendixPotential_central_bounds β
  obtain ⟨B,D,hB,hD,hBounds⟩ := appendixPhaseAmplitudePhaseSlope_central_bounds hβ
  let C := 2*A+B+2*D
  have hA₀ : 0≤A := zero_le_one.trans hA
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n t ht
  dsimp only
  intro hN hcut
  let N := shiftedSize β (n+1)
  let P := appendixPhaseSpeed hβ n
  have hn : 0<N := zero_lt_one.trans_le hN
  have hπ : π/2<π := by linarith only [pi_pos]
  have hSector (x : ℝ) (hx : x∈Icc (0:ℝ) (π/2)) :
      x∈Ico (0:ℝ) π ∧ appendixPhaseCutoff β≤N*(π-x) :=
    ⟨⟨hx.1,hx.2.trans_lt hπ⟩,hcut.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hx.2]) hn.le)⟩
  have hSpeed (x : ℝ) (hx : x∈Icc (0:ℝ) (π/2)) : N/2≤P x :=
    (appendixPhaseCutoff_le_speed hβ n (hSector x hx).1 (hSector x hx).2).1
  obtain ⟨χ,_,hχ,hDeriv,hDeriv₂,_⟩ :=
    appendixPhase_remainder_in_phase_coordinate hβ n (hSector t ht).1 (hSector t ht).2
  refine ⟨χ,?_,?_⟩
  · intro x hx
    refine ⟨hχ x hx,?_⟩
    have hx' : x∈Icc (0:ℝ) (π/2) := ⟨hx.1,hx.2.trans ht.2⟩
    have hp : 0<P x := (by positivity : 0<N/2).trans_le (hSpeed x hx')
    rw [hχ x hx]
    change |edgePotential β x/P x|≤C/N
    rw [abs_div,abs_of_pos hp]
    calc
      _ ≤ A/P x := div_le_div_of_nonneg_right (hPotential x hx').1 hp.le
      _ ≤ A/(N/2) := div_le_div_of_nonneg_left hA₀ (by positivity) (hSpeed x hx')
      _ = (2*A)/N := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp only [C]; linarith only [hB,hD]) hn.le
  · intro x hx
    have hx' : x∈Icc (0:ℝ) (π/2) := ⟨hx.1,hx.2.trans ht.2⟩
    have hp : 0<P x := (by positivity : 0<N/2).trans_le (hSpeed x hx')
    obtain ⟨h₁,h₂⟩ := hBounds n x hx' hN (hSector x hx').2
    have hf := hDeriv x hx
    rw [← appendixPhaseAmplitudePhaseSlope_eq hβ n hp.ne'] at hf
    refine ⟨hf,?_,hDeriv₂ x hx,?_⟩
    · rw [hf.deriv]
      exact h₁.trans (div_le_div_of_nonneg_right (by dsimp only [C]; linarith only [hA₀,hD]) (by positivity))
    · rw [(hDeriv₂ x hx).deriv,abs_div,abs_of_pos hp]
      calc
        _ ≤ (D/N^2)/P x := div_le_div_of_nonneg_right h₂ hp.le
        _ ≤ (D/N^2)/(N/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (hSpeed x hx')
        _ = (2*D)/N^3 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by dsimp only [C]; linarith only [hA₀,hB]) (by positivity)

private theorem integral_inverse_far_cube {t : ℝ} (ht : t ∈ Ico (0:ℝ) π) :
    (∫ x in 0..t, 1/(π-x)^3) ≤ 1/(2*(π-t)^2) := by
  let f (x : ℝ) := 1/(2*(π-x)^2)
  have hpos (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : 0<π-x := sub_pos.mpr (hx.2.trans_lt ht.2)
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : HasDerivAt f (1/(π-x)^3) x := by
    have hden := (((hasDerivAt_const x π).sub (hasDerivAt_id x)).pow 2).const_mul 2
    have hz : 0<2*(π-x)^2 := mul_pos (by norm_num) (sq_pos_of_pos (hpos x hx))
    convert (hasDerivAt_const x (1:ℝ)).div hden hz.ne' using 1
    · rfl
    · dsimp
      field_simp [(hpos x hx).ne']
      ring
  have hc : ContinuousOn (fun x => 1/(π-x)^3) (Icc (0:ℝ) t) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact pow_ne_zero _ (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => h x (by simpa only [uIcc_of_le ht.1] using hx))
    (hc.intervalIntegrable_of_Icc ht.1)]
  change f t-f 0 ≤ f t
  exact sub_le_self _ (by dsimp [f]; positivity)

theorem appendixPhaseRemainder_sector_bound (hβ : -1 < β) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) π)
    (hcut : appendixPhaseCutoff β ≤ shiftedSize β (n+1)*(π-t)) :
    let N := shiftedSize β (n+1)
    let C := appendixPotentialAbsConstant β/2+appendixPhaseAmplitudeSlopeConstant β/8
    |appendixPhaseRemainder hβ n t| ≤ C/(N^2*(π-t)^2) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let K := appendixPhaseAmplitudeSlopeConstant β
  let φ := pruferPhase hβ n
  let D := appendixPhaseAmplitudeSlope hβ n
  have hN : 0<N := shiftedSize_pos hβ (Nat.succ_pos n)
  have hK : 0≤K := by dsimp [K,appendixPhaseAmplitudeSlopeConstant,appendixPotentialSlopeAbsConstant]; positivity
  have hcut' (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) :
      appendixPhaseCutoff β ≤ N*(π-x) := hcut.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) hN.le)
  have ht' (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : x ∈ Ico (0:ℝ) π := ⟨hx.1,hx.2.trans_lt ht.2⟩
  have hdom : Icc (0:ℝ) t ⊆ Ioo (-π) π :=
    fun x hx => ⟨(neg_lt_zero.mpr pi_pos).trans_le hx.1,(ht' x hx).2⟩
  have hP (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : appendixPhaseSpeed hβ n x ≠ 0 :=
    ((by positivity : 0<N/2).trans_le (appendixPhaseCutoff_le_speed hβ n (ht' x hx) (hcut' x hx)).1).ne'
  let F (x : ℝ) := D x*sin (2*φ x)
  let G (x : ℝ) := (K/N)*(1/(π-x)^3)
  have hF : ContinuousOn F (Icc (0:ℝ) t) := by
    have hf : ContinuousOn φ (Icc (0:ℝ) t) := fun _ hx =>
      (pruferPhase_hasDerivAt hβ n (hdom hx)).continuousAt.continuousWithinAt
    exact (appendixPhaseAmplitudeSlope_continuousOn hβ n hdom hP).mul
      (continuous_sin.comp_continuousOn (continuousOn_const.mul hf))
  have hG : ContinuousOn G (Icc (0:ℝ) t) := by
    apply continuousOn_const.mul
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact pow_ne_zero _ (sub_pos.mpr (ht' x hx).2).ne'
  have hI : |(∫ x in 0..t, F x)| ≤ (K/N)*(1/(2*(π-t)^2)) := by
    calc
      _ ≤ ∫ x in 0..t, |F x| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ x in 0..t, G x := by
        apply intervalIntegral.integral_mono_on ht.1
          ((continuous_abs.comp_continuousOn hF).intervalIntegrable_of_Icc ht.1)
          (hG.intervalIntegrable_of_Icc ht.1)
        intro x hx
        dsimp only [F,Function.comp_apply]
        rw [abs_mul]
        have hi : |D x| ≤ K/(N*(π-x)^3) := appendixPhaseAmplitudeSlope_abs_le hβ n (ht' x hx) (hcut' x hx)
        calc
          _ ≤ (K/(N*(π-x)^3))*1 := mul_le_mul hi (abs_sin_le_one _) (abs_nonneg _)
            (div_nonneg hK (mul_nonneg hN.le (pow_nonneg (sub_nonneg.mpr (ht' x hx).2.le) _)))
          _ = G x := by
            dsimp only [G]
            simp only [div_eq_mul_inv,mul_inv_rev]
            ring
      _ = (K/N)*(∫ x in 0..t, 1/(π-x)^3) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_inverse_far_cube ht) (by positivity)
  let A := appendixPotentialAbsConstant β
  have hA : 0≤A := by dsimp [A,appendixPotentialAbsConstant]; positivity
  have hu : 0<π-t := sub_pos.mpr ht.2
  have hχ : |appendixPhaseAmplitude hβ n t*sin (2*φ t)|≤2*A/(N*(π-t)^2) := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul
      (appendix_prufer_sector_amplitude hβ n ht hcut).2.2.1 (abs_sin_le_one _)
      (abs_nonneg _) (show 0≤2*A/(N*(π-t)^2) by positivity)
  rw [appendixPhaseRemainder_parts hβ n ht hP,abs_div,
    abs_of_pos (show 0<4*N by positivity)]
  calc
    _ ≤ (|appendixPhaseAmplitude hβ n t*sin (2*φ t)|+|(∫ x in 0..t, F x)|)/(4*N) :=
      div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
    _ ≤ ((2*A)/(N*(π-t)^2)+(K/N)*(1/(2*(π-t)^2)))/(4*N) :=
      div_le_div_of_nonneg_right (add_le_add hχ hI) (by positivity)
    _ = (A/2+K/8)/(N^2*(π-t)^2) := by
      field_simp [hN.ne',hu.ne']
      ring

end
end PersymmetricExtremals
