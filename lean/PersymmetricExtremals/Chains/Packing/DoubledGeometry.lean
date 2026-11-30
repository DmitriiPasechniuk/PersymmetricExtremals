import PersymmetricExtremals.Chains.Packing.ArticleGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace PersymmetricExtremals.Chains.Packing

open Operators Matrix Real
noncomputable section

variable {n : ℕ} (J : Jacobi n)

private theorem coth_log {t : ℝ} (ht : 0 < t) :
    let x := (1/2:ℝ)*log (1+1/t)
    cosh x / sinh x = 1+2*t := by
  intro x
  have he : exp (2*x) = 1+1/t := by
    dsimp [x]
    rw [show 2*((1/2:ℝ)*log (1+1/t)) = log (1+1/t) by ring, exp_log (by positivity)]
  have he' : exp x * exp x = 1+1/t := by rw [← exp_add, ← two_mul, he]
  have hne : exp x - exp (-x) ≠ 0 := by
    intro h
    have hh := congrArg (fun y => y*exp x) (sub_eq_zero.mp h)
    rw [he', ← exp_add, neg_add_cancel, exp_zero] at hh
    have hh' : 0 < 1/t := by positivity
    linarith
  rw [cosh_eq, sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  apply (div_eq_iff hne).mpr
  apply mul_right_cancel₀ (exp_pos x).ne'
  rw [add_mul, mul_assoc, sub_mul, he', ← exp_add, neg_add_cancel, exp_zero]
  field_simp [ht.ne']
  ring

theorem doubled_positions (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible) :
    packingX J hn ⟨0, by omega⟩ = 0 ∧ StrictMono (packingX J hn) ∧
    (∀ k l : Fin (2*n), J.lift.green k l =
      sqrt (J.lift.green k k * J.lift.green l l) * exp (-|packingX J hn k - packingX J hn l|)) ∧
    (∀ (k l : Fin (2*n)), k.val+1 = l.val →
      packingX J hn l - packingX J hn k =
        -log (J.lift.green k l / sqrt (J.lift.green k k * J.lift.green l l))) := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive hc
  obtain ⟨hD,_⟩ := J.lift_pencils hp hm
  obtain ⟨hirD,hzero⟩ := J.lift_centered hp hir
  refine ⟨J.lift.position_zero _, J.lift.position_strictMono _ hD hzero hirD,
    J.lift.green_exponential _ hD hzero hirD, ?_⟩
  intro k l hkl
  have ha := mul_pos (J.lift.green_entry_pos hD hirD k k) (J.lift.green_entry_pos hD hirD l l)
  have hb := J.lift.green_entry_pos hD hirD k l
  change J.lift.position _ l - J.lift.position _ k = _
  rw [J.lift.position_difference _ hD hirD k l (by omega),
    log_div ha.ne' (pow_ne_zero 2 hb.ne'), log_pow,
    log_div hb.ne' (sqrt_ne_zero'.mpr ha), log_sqrt ha.le]
  ring

theorem doubled_hyperbolic_lengths (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible) :
    (∀ (k l : Fin (2*n)), k.val+1 = l.val →
      J.lift.green k k * J.lift.green l l - J.lift.green k l^2 =
        J.lift.green k l / sqrt (J.lift.data.aSq l.val) ∧
      cosh (packingX J hn l - packingX J hn k) / sinh (packingX J hn l - packingX J hn k) =
        1+2*sqrt (J.lift.data.aSq l.val)*J.lift.green k l) ∧
    (∀ k : Fin (2*n), 2*J.lift.green k k =
      (1+2*J.lift.incomingFlow k) + (1+2*J.lift.edgeFlow k)) ∧
    (∀ k : Fin (2*n), k.val = 0 → 1+2*J.lift.incomingFlow k = 1) ∧
    (∀ k : Fin (2*n), k.val+1 = 2*n → 1+2*J.lift.edgeFlow k = 1) := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive hc
  obtain ⟨hD,_⟩ := J.lift_pencils hp hm
  obtain ⟨hirD,hzero⟩ := J.lift_centered hp hir
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l hkl
    have hl : 0 < sqrt (J.lift.data.aSq l.val) := sqrt_pos.mpr (hirD _ (by omega) l.isLt)
    have hk : k.val+1 < 2*n := by omega
    have hFlow : J.lift.edgeFlow k = sqrt (J.lift.data.aSq l.val)*J.lift.green k l := by
      rw [Jacobi.edgeFlow, dite_eq_left hk]
      have e : (⟨k.val+1,hk⟩ : Fin (2*n)) = l := Fin.ext hkl
      rw [e, hkl]
    constructor
    · apply (eq_div_iff hl.ne').mpr
      rw [mul_comm]
      exact J.lift.green_neighbor_minor hD hzero k l hkl
    · change cosh (J.lift.position _ l - J.lift.position _ k) /
        sinh (J.lift.position _ l - J.lift.position _ k) = _
      rw [J.lift.position_spacing _ hD hzero hirD k l hkl]
      have h := coth_log (J.lift.edgeFlow_pos hD hirD k hk)
      dsimp at h
      linear_combination h + 2*hFlow
  · intro k
    linarith only [J.lift.centered_green_diagonal hD hzero k]
  · intro k hk
    simp [Jacobi.incomingFlow, hk]
  · intro k hk
    simp [Jacobi.edgeFlow, hk]

/-- The adjacent room available to an interval, in the printed hyperbolic form. -/
theorem doubled_spacing_tanh (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible)
    (k l : Fin (2*n)) (hkl : k.val+1 = l.val) :
    1/(1+2*J.lift.edgeFlow k) = tanh (packingX J hn l-packingX J hn k) ∧
    tanh (packingX J hn l-packingX J hn k) ≤ packingX J hn l-packingX J hn k := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive hc
  obtain ⟨hD,_⟩ := J.lift_pencils hp hm
  obtain ⟨hirD,hzero⟩ := J.lift_centered hp hir
  have ht := J.lift.edgeFlow_pos hD hirD k (by omega)
  let t := J.lift.edgeFlow k
  change 0 < t at ht
  have hp := J.lift.position_spacing (by omega) hD hzero hirD k l hkl
  change packingX J hn l-packingX J hn k = (1/2:ℝ)*log (1+1/t) at hp
  rw [hp]
  have he := coth_log ht
  dsimp at he
  have hT : 1/(1+2*t) = tanh ((1/2:ℝ)*log (1+1/t)) := by
    rw [Real.tanh_eq_sinh_div_cosh, one_div, ← he, inv_div]
  refine ⟨hT, ?_⟩
  rw [← hT, add_comm (1:ℝ)]
  exact Geometry.spacing_lower_bound t ht

theorem packing_right_tanh (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible)
    (i : Fin n) :
    let c := packingCenter J hn i
    let x := packingX J hn ⟨2*i.val+1,by omega⟩
    packingRight J hn i-c ≤ 1/packingEtaPlus J i ∧
    1/packingEtaPlus J i = tanh (x-c) ∧ tanh (x-c) ≤ x-c := by
  intro c x
  let k := Centering.interleave n (Sum.inl i)
  let l : Fin (2*n) := ⟨2*i.val+1,by omega⟩
  have hkl : k.val+1 = l.val := by simp [k,l]
  obtain ⟨hm,hp,_⟩ := packing_eta J hc hir i
  refine ⟨?_, doubled_spacing_tanh J hn hc hir k l hkl⟩
  change c + 4*packingEtaMinus J i/(packingEtaMinus J i+packingEtaPlus J i)^2-c ≤ _
  rw [add_sub_cancel_left]
  exact part_le_inv _ _ hm hp

theorem packing_left_tanh (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible)
    (i : Fin n) (hi : 0 < i.val) :
    let c := packingCenter J hn i
    let x := packingX J hn ⟨2*i.val-1,by omega⟩
    c-packingLeft J hn i ≤ 1/packingEtaMinus J i ∧
    1/packingEtaMinus J i = tanh (c-x) ∧ tanh (c-x) ≤ c-x := by
  intro c x
  let k := Centering.interleave n (Sum.inl i)
  let l : Fin (2*n) := ⟨2*i.val-1,by omega⟩
  have hlk : l.val+1 = k.val := by simp [k,l]; omega
  obtain ⟨hm,hp,_⟩ := packing_eta J hc hir i
  have he : packingEtaMinus J i = 1+2*J.lift.edgeFlow l := by
    unfold packingEtaMinus
    rw [J.lift.incomingFlow_eq_edgeFlow l k hlk]
  refine ⟨?_, ?_⟩
  · change c - (c-4*packingEtaPlus J i/(packingEtaMinus J i+packingEtaPlus J i)^2) ≤ _
    rw [sub_sub_cancel, add_comm (packingEtaMinus J i)]
    exact part_le_inv _ _ hp hm
  · rw [he]
    exact doubled_spacing_tanh J hn hc hir l k hlk

end
end PersymmetricExtremals.Chains.Packing
