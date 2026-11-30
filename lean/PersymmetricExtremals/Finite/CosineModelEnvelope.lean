import PersymmetricExtremals.Finite.CosineSmallEnvelope
import PersymmetricExtremals.Finite.CosineLargeAngleEnvelope
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Fintype.Order

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set Metric Polynomial
noncomputable section

private theorem cosine_envelope_finite_dimensions {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n<7, ∀ m≤n, ∀ θ∈cosineEnvelopeStrip n,
      ‖complexModelValue n hγ hd m (Complex.cos θ)‖≤C := by
  classical
  let I := Σ n : Fin 7, Fin (n.val+1)
  let F (i : I) (θ : ℂ) := ‖complexModelValue i.1.val hγ hd i.2.val (Complex.cos θ)‖
  have hF (i : I) : Continuous (F i) := by
    let P := normalizedLeading (model i.1.val γ d hγ hd) i.2.val
    exact ((P.continuous_eval₂ (algebraMap ℝ ℂ)).comp Complex.continuous_cos).norm
  have hBound (i : I) : ∃ C : ℝ, ∀ θ∈closedBall (0:ℂ) (π+4), F i θ≤C := by
    obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) (π+4)).image (hF i)).bddAbove
    exact ⟨C,fun θ hθ => hC (mem_image_of_mem _ hθ)⟩
  choose B hB using hBound
  obtain ⟨D,hD⟩ := _root_.Finite.bddAbove_range B
  refine ⟨1+|D|,by positivity,?_⟩
  intro n hn m hm θ hθ
  let i : I := ⟨⟨n,hn⟩,⟨m,Nat.lt_succ_of_le hm⟩⟩
  have hBall : θ∈closedBall (0:ℂ) (π+4) := by
    simpa only [mem_closedBall,dist_zero_right] using cosine_envelope_norm_le hθ
  exact ((hB i θ hBall).trans (hD ⟨i,rfl⟩)).trans
    ((le_abs_self D).trans (le_add_of_nonneg_left zero_le_one))

/-- The complex envelope of Lemma A.8 in every dimension, including the value at zero angle. -/
theorem cosine_model_envelope {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ m≤n, (m:ℝ)≤((n:ℝ)+1)/2+1 → ∀ θ∈cosineEnvelopeStrip n,
      let p := complexModelValue n hγ hd m (Complex.cos θ)
      ‖p‖≤C*((m:ℝ)+1)^γ ∧ (θ≠0 → ‖p‖≤C*‖θ‖^(-γ)) := by
  obtain ⟨A,hA,hSmall⟩ := cosine_small_angle_envelope hγ hd
  obtain ⟨B,hB,hLarge⟩ := cosine_large_angle_envelope hγ hd
  obtain ⟨P,hP,hFinite⟩ := cosine_envelope_finite_dimensions hγ hd
  let T := π+4
  let D := P*max 1 (T^γ)
  let C := max A (max B D)
  have hAC : A≤C := le_max_left _ _
  have hBC : B≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hA.trans_le hAC,?_⟩
  intro n m hm hRange θ hθ
  dsimp only
  let p := complexModelValue n hγ hd m (Complex.cos θ)
  let M := (m:ℝ)+1
  let r := ‖θ‖
  have hM : 0<M := by dsimp only [M]; positivity
  have hM₁ : 1≤M := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hr : 0≤r := norm_nonneg _
  change ‖p‖≤C*M^γ ∧ (θ≠0 → ‖p‖≤C*r^(-γ))
  by_cases hs : ‖θ‖≤8/((n:ℝ)+1) ∨ ((m:ℝ)+1)*‖θ‖≤2
  · obtain ⟨hl,hu⟩ := hSmall n m hm hRange θ hθ hs
    exact ⟨hl.trans (mul_le_mul_of_nonneg_right hAC (rpow_nonneg hM.le _)),fun hz =>
      (hu hz).trans (mul_le_mul_of_nonneg_right hAC (rpow_nonneg hr _))⟩
  by_cases hn : 7≤n
  · have hL : 2<M*r := lt_of_not_ge (not_or.mp hs).2
    have hr' : 0<r := pos_of_mul_pos_right (zero_lt_two.trans hL) hM.le
    have hOne : (1:ℝ)≤M*r := by linarith only [hL]
    have hPow : r^(-γ)≤M^γ := by
      rw [rpow_neg hr,← one_div]
      apply (div_le_iff₀ (rpow_pos_of_pos hr' _)).mpr
      rw [← mul_rpow hM.le hr]
      exact one_le_rpow hOne hγ.le
    have hl : ‖p‖≤C*r^(-γ) := (hLarge n hn m hm hRange θ hθ hL).trans
      (mul_le_mul_of_nonneg_right hBC (rpow_nonneg hr _))
    exact ⟨hl.trans (mul_le_mul_of_nonneg_left hPow (hA.trans_le hAC).le),fun _ => hl⟩
  · have hFinite' : ‖p‖≤P := hFinite n (lt_of_not_ge hn) m hm θ hθ
    have hPC : P≤C := (le_mul_of_one_le_right hP.le (le_max_left _ _)).trans hDC
    refine ⟨(hFinite'.trans hPC).trans
      (le_mul_of_one_le_right (hA.trans_le hAC).le (one_le_rpow hM₁ hγ.le)),?_⟩
    intro hz
    have hr' : 0<r := norm_pos_iff.mpr hz
    have hR : r≤T := cosine_envelope_norm_le hθ
    have hPow : (1:ℝ)≤T^γ*r^(-γ) := by
      rw [rpow_neg hr,← div_eq_mul_inv]
      exact (one_le_div (rpow_pos_of_pos hr' γ)).mpr (rpow_le_rpow hr hR hγ.le)
    calc
      _ ≤ P := hFinite'
      _ ≤ P*(T^γ*r^(-γ)) := le_mul_of_one_le_right hP.le hPow
      _ = P*T^γ*r^(-γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) hP.le).trans hDC) (rpow_nonneg hr _)

end
end PersymmetricExtremals.Finite.CosineModel
