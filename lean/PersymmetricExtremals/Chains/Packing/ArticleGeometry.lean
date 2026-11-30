import PersymmetricExtremals.Chains.Packing.Normalization

namespace PersymmetricExtremals.Chains.Packing

open Operators Matrix Real Set
noncomputable section

variable {n : ℕ} (J : Jacobi n)

def packingX (_hn : 0 < n) (k : Fin (2*n)) : ℝ := J.lift.position (by omega) k

def packingCenter (hn : 0 < n) (i : Fin n) : ℝ := J.representationPoint hn i

def packingEtaMinus (i : Fin n) : ℝ :=
  1 + 2 * J.lift.incomingFlow (Centering.interleave n (Sum.inl i))

def packingEtaPlus (i : Fin n) : ℝ :=
  1 + 2 * J.lift.edgeFlow (Centering.interleave n (Sum.inl i))

def packingLeft (hn : 0 < n) (i : Fin n) : ℝ :=
  packingCenter J hn i - 4 * packingEtaPlus J i / (packingEtaMinus J i+packingEtaPlus J i)^2

def packingRight (hn : 0 < n) (i : Fin n) : ℝ :=
  packingCenter J hn i + 4 * packingEtaMinus J i / (packingEtaMinus J i+packingEtaPlus J i)^2

theorem packing_contractive (h : ∀ x ∈ spectrum ℝ J.matrix, x ∈ Ioo (-1) 1) :
    opNorm J.matrix < 1 := by
  apply J.contractive_of_pencils
  · have hp := J.affine_posDef 1 (-1) (fun x hx => by linarith [(h x hx).2])
    simpa [Matrix.scalar, sub_eq_add_neg] using hp
  · have hp := J.affine_posDef 1 1 (fun x hx => by linarith [(h x hx).1])
    simpa [Matrix.scalar] using hp

theorem packing_eta (hc : opNorm J.matrix < 1) (hir : J.Irreducible) (i : Fin n) :
    0 < packingEtaMinus J i ∧ 0 < packingEtaPlus J i ∧
      packingEtaMinus J i + packingEtaPlus J i = 4 * J.green i i := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive hc
  obtain ⟨hD,_⟩ := J.lift_pencils hp hm
  obtain ⟨hirD,hzero⟩ := J.lift_centered hp hir
  let k := Centering.interleave n (Sum.inl i)
  have hg := J.lift.centered_green_diagonal hD hzero k
  rw [J.lift_green_odd hp hm] at hg
  have hl : 0 ≤ J.lift.incomingFlow k := by
    by_cases hk : 0 < k.val
    · rw [Jacobi.incomingFlow, dite_eq_left hk]
      exact mul_nonneg (sqrt_nonneg _) (J.lift.green_entry_pos hD hirD _ _).le
    · simp [Jacobi.incomingFlow, hk]
  have hr : 0 < J.lift.edgeFlow k := by
    apply J.lift.edgeFlow_pos hD hirD
    simp only [k, Centering.interleave_left]
    omega
  dsimp [packingEtaMinus, packingEtaPlus]
  change 0 < 1+2*J.lift.incomingFlow k ∧ 0 < 1+2*J.lift.edgeFlow k ∧ _
  exact ⟨by linarith, by linarith, by linarith⟩

theorem part_le_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    4*a/(a+b)^2 ≤ 1/b := by
  apply (div_le_div_iff₀ (sq_pos_of_pos (add_pos ha hb)) hb).mpr
  nlinarith [sq_nonneg (a-b)]

theorem packing_right_bound (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible)
    (i : Fin n) : packingRight J hn i ≤ packingX J hn ⟨2*i.val+1,by omega⟩ := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive hc
  obtain ⟨hD,_⟩ := J.lift_pencils hp hm
  obtain ⟨hirD,hzero⟩ := J.lift_centered hp hir
  let k := Centering.interleave n (Sum.inl i)
  let s : Fin (2*n) := ⟨2*i.val+1,by omega⟩
  have hks : k.val+1 = s.val := by simp [k,s]
  have hf := J.lift.edgeFlow_pos hD hirD k (by rw [hks]; exact s.isLt)
  have hspacing := J.lift.position_spacing (by omega) hD hzero hirD k s hks
  obtain ⟨hl,hr,_⟩ := packing_eta J hc hir i
  have hspan : 1 / packingEtaPlus J i ≤ (1/2:ℝ)*log (1+1/J.lift.edgeFlow k) := by
    change 1/(1+2*J.lift.edgeFlow k) ≤ _
    rw [add_comm 1 (2*J.lift.edgeFlow k)]
    exact Geometry.spacing_lower_bound _ hf
  have hlen := (part_le_inv _ _ hl hr).trans hspan
  change 4 * packingEtaMinus J i / (packingEtaMinus J i + packingEtaPlus J i)^2 ≤
    (1/2:ℝ)*log (1+1/J.lift.edgeFlow k) at hlen
  change J.lift.position (by omega) k +
    4 * packingEtaMinus J i / (packingEtaMinus J i + packingEtaPlus J i)^2 ≤ J.lift.position (by omega) s
  linarith

theorem packing_left_bound (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible)
    (i : Fin n) (hi : 0 < i.val) : packingX J hn ⟨2*i.val-1,by omega⟩ ≤ packingLeft J hn i := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive hc
  obtain ⟨hD,_⟩ := J.lift_pencils hp hm
  obtain ⟨hirD,hzero⟩ := J.lift_centered hp hir
  let k := Centering.interleave n (Sum.inl i)
  let s : Fin (2*n) := ⟨2*i.val-1,by omega⟩
  have hsk : s.val+1 = k.val := by simp [k,s]; omega
  have hf := J.lift.edgeFlow_pos hD hirD s (by rw [hsk]; exact k.isLt)
  have hspacing := J.lift.position_spacing (by omega) hD hzero hirD s k hsk
  obtain ⟨hl,hr,_⟩ := packing_eta J hc hir i
  have hlen := part_le_inv _ _ hr hl
  rw [add_comm (packingEtaPlus J i)] at hlen
  have he : packingEtaMinus J i = 1+2*J.lift.edgeFlow s := by
    unfold packingEtaMinus
    rw [J.lift.incomingFlow_eq_edgeFlow s k hsk]
  have hspan : 1 / packingEtaMinus J i ≤ (1/2:ℝ)*log (1+1/J.lift.edgeFlow s) := by
    rw [he, add_comm 1]
    exact Geometry.spacing_lower_bound _ hf
  have hlen' := hlen.trans hspan
  change J.lift.position (by omega) s ≤ J.lift.position (by omega) k -
    4 * packingEtaPlus J i / (packingEtaMinus J i + packingEtaPlus J i)^2
  linarith

theorem packing_ordered (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible)
    (i j : Fin n) (hij : i < j) : packingRight J hn i ≤ packingLeft J hn j := by
  obtain ⟨hm,hp⟩ := J.pencils_of_contractive hc
  obtain ⟨hD,_⟩ := J.lift_pencils hp hm
  obtain ⟨hirD,hzero⟩ := J.lift_centered hp hir
  have hj : 0 < j.val := by omega
  apply (packing_right_bound J hn hc hir i).trans
  apply le_trans _ (packing_left_bound J hn hc hir j hj)
  apply (J.lift.position_strictMono (by omega) hD hzero hirD).monotone
  change 2*i.val+1 ≤ 2*j.val-1
  omega

/-- The intervals with the two exact proportions from §2.1. -/
def articlePacking (hn : 0 < n) (hc : opNorm J.matrix < 1) (hir : J.Irreducible) :
    Representation J.green 0 where
  point := packingCenter J hn
  left := packingLeft J hn
  right := packingRight J hn
  diagonal_pos i := (J.pencils_of_contractive hc).1.inv.diag_pos
  length i := by
    obtain ⟨hl,hr,he⟩ := packing_eta J hc hir i
    unfold packingLeft packingRight
    have hsum : packingEtaMinus J i+packingEtaPlus J i ≠ 0 := (add_pos hl hr).ne'
    calc
      _ = 4/(packingEtaMinus J i+packingEtaPlus J i) := by field_simp [hsum]; ring
      _ = _ := by rw [he]; field_simp
  point_mem i := by
    obtain ⟨hl,hr,_⟩ := packing_eta J hc hir i
    exact ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  disjoint i j hij := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with hi | hj
    · exact (not_lt_of_ge ((hx.2.trans (packing_ordered J hn hc hir i j hi)))) hy.1
    · exact (not_lt_of_ge ((hy.2.trans (packing_ordered J hn hc hir j i hj)))) hx.1
  error i j := by
    change |J.green i j - sqrt (J.green i i*J.green j j) *
      exp (-|J.representationPoint hn i-J.representationPoint hn j|)| ≤ _
    rw [J.green_representation hn hc hir i j, sub_self, abs_zero]
    positivity

end
end PersymmetricExtremals.Chains.Packing
