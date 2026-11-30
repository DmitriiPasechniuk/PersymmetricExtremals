import PersymmetricExtremals.Jacobi.AppendixAngleSpacing
import PersymmetricExtremals.Finite.CosineAffine
import PersymmetricExtremals.Finite.CosineLegendreEdgeEstimate

namespace PersymmetricExtremals

open Real Set
open Finite.CosineModel
noncomputable section

private theorem sin_le_angleDistance {x : ℝ} (hx : x ∈ Icc (0:ℝ) π) :
    sin x ≤ min x (π-x) := by
  refine le_min (sin_le hx.1) ?_
  rw [← sin_pi_sub x]
  exact sin_le (sub_nonneg.mpr hx.2)

private theorem cosine_difference_angle_bounds {x y : ℝ}
    (hx : x ∈ Ioo (0:ℝ) π) (hy : y ∈ Ioo (0:ℝ) π) (hxy : x<y) :
    let u := min (x+y) (2*π-(x+y))
    (2/π^2)*u*(y-x) ≤ cos x-cos y ∧ cos x-cos y ≤ u*(y-x)/2 := by
  dsimp only
  let a := (x+y)/2
  let b := (y-x)/2
  let u := min (x+y) (2*π-(x+y))
  have ha : a ∈ Icc (0:ℝ) π := ⟨by dsimp [a]; linarith only [hx.1,hy.1],
    by dsimp [a]; linarith only [hx.2,hy.2]⟩
  have hb : b ∈ Icc (0:ℝ) (π/2) := ⟨by dsimp [b]; linarith only [hxy],
    by dsimp [b]; linarith only [hy.2,hx.1]⟩
  have hh : min a (π-a)=u/2 := by
    change min ((x+y)/2) (π-(x+y)/2)=u/2
    rw [show π-(x+y)/2=(2*π-(x+y))/2 by ring,
      min_div_div_right (by norm_num : (0:ℝ)≤2)]
  have hu : 0 ≤ u := le_min (by linarith only [hx.1,hy.1]) (by linarith only [hx.2,hy.2])
  have hsa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
  have hsb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith only [hb.2,pi_pos])
  have h₁ := linear_lower_sin ha
  rw [hh] at h₁
  have h₂ := mul_le_sin hb.1 hb.2
  have h₃ := sin_le_angleDistance ha
  rw [hh] at h₃
  have h₄ := sin_le hb.1
  have he : cos x-cos y=2*sin a*sin b := by
    rw [cos_sub_cos,show (x-y)/2=-b by dsimp [b]; ring,sin_neg]
    dsimp only [a]
    ring
  rw [he]
  constructor
  · have h := mul_le_mul h₁ h₂ (show 0 ≤ (2/π)*b by positivity) hsa
    apply (show (2/π^2)*u*(y-x) = 2*((2/π)*(u/2)*((2/π)*b)) by dsimp [b]; ring).le.trans
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    ring
  · have h := mul_le_mul h₃ h₄ hsb (show 0 ≤ u/2 by positivity)
    calc
      _ = 2*(sin a*sin b) := by ring
      _ ≤ 2*((u/2)*b) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by dsimp [b]; ring

/-- The scale in (A.10) uses printed indices from one to `n+1`. -/
def appendixNodePairScale {n : ℕ} (i j : Fin (n+1)) : ℝ :=
  |(j.val:ℝ)-(i.val:ℝ)| *
    min ((i.val:ℝ)+(j.val:ℝ)+2) (2*((n:ℝ)+1)-(i.val:ℝ)-(j.val:ℝ))/
    ((n:ℝ)+1)^2

private theorem appendixNodePairScale_comm {n : ℕ} (i j : Fin (n+1)) :
    appendixNodePairScale i j=appendixNodePairScale j i := by
  unfold appendixNodePairScale
  rw [abs_sub_comm (j.val:ℝ) (i.val:ℝ)]
  have hL : (i.val:ℝ)+(j.val:ℝ)+2=(j.val:ℝ)+(i.val:ℝ)+2 := by ring
  have hR : 2*((n:ℝ)+1)-(i.val:ℝ)-(j.val:ℝ)=2*((n:ℝ)+1)-(j.val:ℝ)-(i.val:ℝ) := by ring
  rw [hL,hR]

private theorem scaled_cosine_difference {x y N S M d L R c C A B : ℝ}
    (hx : x ∈ Ioo (0:ℝ) π) (hy : y ∈ Ioo (0:ℝ) π) (hxy : x<y)
    (hN : 0<N) (hS : 0<S) (hNL : (3/4)*S ≤ N) (hNU : N ≤ M*S)
    (hd : 0≤d) (hL : 0≤L) (hR : 0≤R)
    (hc : 0<c) (hC : 0<C) (hA : 0<A) (hB : 0<B)
    (hl₀ : c*L/N ≤ x+y) (hl₁ : x+y ≤ C*L/N)
    (hr₀ : c*R/N ≤ 2*π-(x+y)) (hr₁ : 2*π-(x+y) ≤ C*R/N)
    (hg₀ : A*d/N ≤ y-x) (hg₁ : y-x ≤ B*d/N) :
    let W := min L R
    (2*c*A/(π^2*M^2))*(d*W/S^2) ≤ cos x-cos y ∧
      cos x-cos y ≤ (C*B/(2*(3/4)^2))*(d*W/S^2) := by
  dsimp only
  let U := min (x+y) (2*π-(x+y))
  let W := min L R
  have hw : 0 ≤ W := le_min hL hR
  have hu : 0 ≤ U := le_min (by linarith only [hx.1,hy.1]) (by linarith only [hx.2,hy.2])
  have hW₀ : c*W/N ≤ U := by
    apply le_min
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)
        hN.le).trans hl₀
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
        hN.le).trans hr₀
  have hW₁ : U ≤ C*W/N := by
    rcases le_total L R with hh | hh
    · change U ≤ C*min L R/N
      rw [min_eq_left hh]
      exact (min_le_left _ _).trans hl₁
    · change U ≤ C*min L R/N
      rw [min_eq_right hh]
      exact (min_le_right _ _).trans hr₁
  obtain ⟨h₀,h₁⟩ := cosine_difference_angle_bounds hx hy hxy
  constructor
  · calc
      _ = (2*c*A/π^2)*(d*W/(M*S)^2) := by ring
      _ ≤ (2*c*A/π^2)*(d*W/N^2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hd hw) (sq_pos_of_pos hN)
          (pow_le_pow_left₀ hN.le hNU 2)) (by positivity)
      _ = (2/π^2)*((c*W/N)*(A*d/N)) := by ring
      _ ≤ (2/π^2)*(U*(y-x)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hW₀ hg₀ (by positivity) hu) (by positivity)
      _ = (2/π^2)*U*(y-x) := by ring
      _ ≤ _ := h₀
  · calc
      _ ≤ U*(y-x)/2 := h₁
      _ ≤ ((C*W/N)*(B*d/N))/2 :=
        div_le_div_of_nonneg_right (mul_le_mul hW₁ hg₁ (sub_nonneg.mpr hxy.le) (by positivity)) (by norm_num)
      _ = (C*B/2)*(d*W/N^2) := by ring
      _ ≤ (C*B/2)*(d*W/((3/4)*S)^2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hd hw) (by positivity)
          (pow_le_pow_left₀ (by positivity) hNL 2)) (by positivity)
      _ = _ := by ring

private theorem shiftedNodes_value_cos {β : ℝ} (hβ : -1 < β) {n : ℕ} (i : Fin (n+1)) :
    (shiftedNodes hβ n).value i=(1-epsilon β n)*cos (modelAngle β i)+epsilon β n := by
  change (1-epsilon β n)*node n (1/2) (betaRight β) i+epsilon β n=_
  unfold node step modelAngle
  rw [beta_size]
  congr 3
  ring

private theorem affine_cosine_gap_scale {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    (1/2:ℝ) ≤ 1-epsilon β n ∧ 1-epsilon β n ≤ 1+|(1/4:ℝ)-β^2| := by
  let N := shiftedSize β (n+1)
  have hn : (3/4:ℝ) ≤ N := by
    have H := shiftedSize_lower hβ (Nat.succ_pos n)
    push_cast at H
    linarith only [H,Nat.cast_nonneg (α := ℝ) n]
  have hd : 1 ≤ 4*N^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hn 2
    nlinarith only [H]
  have hd' : 0 < 4*N^2 := zero_lt_one.trans_le hd
  have he : epsilon β n ≤ 1/2 := by
    change (1/4-β^2)/(4*N^2) ≤ 1/2
    apply (div_le_iff₀ hd').mpr
    nlinarith only [hd,sq_nonneg β]
  have he' : |epsilon β n| ≤ |(1/4:ℝ)-β^2| := by
    change |((1/4:ℝ)-β^2)/(4*N^2)| ≤ _
    rw [abs_div,abs_of_pos hd']
    apply (div_le_iff₀ hd').mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (abs_nonneg ((1/4:ℝ)-β^2))
  exact ⟨by linarith only [he],by linarith only [(neg_le_abs (epsilon β n)).trans he']⟩

theorem appendix_node_gap {β : ℝ} (hβ : -1 < β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i j : Fin (n+1), i≠j →
      let r := appendixNodePairScale i j
      let z := (articleNodes β hβ (n+1)).value
      let z₀ := (shiftedNodes hβ n).value
      c*r ≤ |z i-z j| ∧ |z i-z j| ≤ C*r ∧
      c*r ≤ |z₀ i-z₀ j| ∧ |z₀ i-z₀ j| ≤ C*r := by
  obtain ⟨c,C,hc,hC,hangles⟩ := appendix_angle_bounds hβ
  let A := π/(1+appendixPotentialFactor β)
  let B := π+2*angleErrorConstant β
  let M := 1+|(β+1/2)/2|
  let P := 2*c*A/(π^2*M^2)
  let Q := C*B/(2*(3/4)^2)
  let U := 1+|(1/4:ℝ)-β^2|
  have hM : 0<M := by dsimp [M]; positivity
  have hA : 0<A := div_pos pi_pos (by linarith only [appendixPotentialFactor_nonneg β])
  have hB : 0<B := by dsimp [B]; linarith only [pi_pos,angleErrorConstant_nonneg β]
  have hP : 0<P := by dsimp only [P]; positivity
  have hQ : 0<Q := by dsimp only [Q]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  refine ⟨P/2,U*Q,by positivity,by positivity,?_⟩
  intro n
  have hordered (i j : Fin (n+1)) (hij : i<j) :
      let r := appendixNodePairScale i j
      let z := (articleNodes β hβ (n+1)).value
      let z₀ := (shiftedNodes hβ n).value
      (P/2)*r ≤ |z i-z j| ∧ |z i-z j| ≤ (U*Q)*r ∧
      (P/2)*r ≤ |z₀ i-z₀ j| ∧ |z₀ i-z₀ j| ≤ (U*Q)*r := by
    dsimp only
    let N := shiftedSize β (n+1)
    let S := (n:ℝ)+1
    let d := (j.val:ℝ)-(i.val:ℝ)
    let Li := (i.val:ℝ)+1
    let Lj := (j.val:ℝ)+1
    let Ri := (appendixFarIndex i:ℝ)
    let Rj := (appendixFarIndex j:ℝ)
    let W := min (Li+Lj) (Ri+Rj)
    let r := appendixNodePairScale i j
    let z := (articleNodes β hβ (n+1)).value
    let z₀ := (shiftedNodes hβ n).value
    have hN := shiftedSize_pos hβ (Nat.succ_pos n)
    have hS : 0<S := by dsimp [S]; positivity
    have hNL : (3/4)*S ≤ N := by
      have H := shiftedSize_lower hβ (Nat.succ_pos n)
      push_cast at H
      exact H
    have hNU : N ≤ M*S := by
      dsimp [N,M,S,shiftedSize]
      push_cast
      have h₁ := le_abs_self ((β+1/2)/2)
      have h₂ := mul_nonneg (abs_nonneg ((β+1/2)/2)) (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [h₁,h₂]
    have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show i.val<j.val from hij))
    have hLi : 0≤Li := by dsimp [Li]; positivity
    have hLj : 0≤Lj := by dsimp [Lj]; positivity
    have hRi : 0≤Ri := Nat.cast_nonneg _
    have hRj : 0≤Rj := Nat.cast_nonneg _
    have hW : 0≤W := le_min (add_nonneg hLi hLj) (add_nonneg hRi hRj)
    have hfar (k : Fin (n+1)) : (appendixFarIndex k:ℝ)=S-(k.val:ℝ) := by
      unfold appendixFarIndex
      rw [Nat.cast_sub k.isLt.le,Nat.cast_succ]
    have he : r=d*W/S^2 := by
      unfold r appendixNodePairScale
      rw [abs_of_pos hd]
      have hl : (i.val:ℝ)+(j.val:ℝ)+2=Li+Lj := by dsimp [Li,Lj]; ring
      have hr : 2*S-(i.val:ℝ)-(j.val:ℝ)=Ri+Rj := by
        dsimp only [Ri,Rj]
        rw [hfar,hfar]
        ring
      rw [hl,hr]
    have hr : 0≤r := by rw [he]; positivity
    have hAπ : A≤π := (div_le_iff₀ (by linarith only [appendixPotentialFactor_nonneg β])).mpr
      (by nlinarith only [mul_nonneg pi_pos.le (appendixPotentialFactor_nonneg β)])
    have hπB : π≤B := by dsimp [B]; linarith only [angleErrorConstant_nonneg β]
    have hie := (edgeAngle_properties hβ i).1
    have hje := (edgeAngle_properties hβ j).1
    obtain ⟨il,iu,il₀,iu₀,irp,iru,irp₀,iru₀⟩ := hangles n i
    obtain ⟨jl,ju,jl₀,ju₀,jrp,jru,jrp₀,jru₀⟩ := hangles n j
    have hb {x y : ℝ} (hx : x∈Ioo (0:ℝ) π) (hy : y∈Ioo (0:ℝ) π) (hxy : x<y)
        (hx₁ : c*Li/N≤x) (hx₂ : x≤C*Li/N) (hy₁ : c*Lj/N≤y) (hy₂ : y≤C*Lj/N)
        (hx₃ : c*Ri/N≤π-x) (hx₄ : π-x≤C*Ri/N) (hy₃ : c*Rj/N≤π-y) (hy₄ : π-y≤C*Rj/N)
        (hg₀ : A*d/N≤y-x) (hg₁ : y-x≤B*d/N) :
        P*r≤cos x-cos y ∧ cos x-cos y≤Q*r := by
      have hl₀ : c*(Li+Lj)/N≤x+y := by rw [mul_add,add_div]; exact add_le_add hx₁ hy₁
      have hl₁ : x+y≤C*(Li+Lj)/N := by rw [mul_add,add_div]; exact add_le_add hx₂ hy₂
      have hr₀ : c*(Ri+Rj)/N≤2*π-(x+y) := by
        rw [mul_add,add_div]
        linarith only [hx₃,hy₃]
      have hr₁ : 2*π-(x+y)≤C*(Ri+Rj)/N := by
        rw [mul_add,add_div]
        linarith only [hx₄,hy₄]
      rw [he]
      exact scaled_cosine_difference hx hy hxy hN hS hNL hNU hd.le
        (add_nonneg hLi hLj) (add_nonneg hRi hRj) hc hC hA hB hl₀ hl₁ hr₀ hr₁ hg₀ hg₁
    obtain ⟨hg₀,hg₁⟩ := appendix_angle_gap hβ hij
    obtain ⟨htrueL,htrueU⟩ := hb hie hje (edgeAngle_strictMono hβ (n+1) hij)
      il iu jl ju irp iru jrp jru hg₀ hg₁
    have him : modelAngle β i ∈ Ioo (0:ℝ) π :=
      ⟨(div_pos (mul_pos hc (zero_lt_one.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _)))) hN).trans_le il₀,
        sub_pos.mp ((div_pos (mul_pos hc (by exact_mod_cast appendixFarIndex_pos i)) hN).trans_le irp₀)⟩
    have hjm : modelAngle β j ∈ Ioo (0:ℝ) π :=
      ⟨(div_pos (mul_pos hc (zero_lt_one.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _)))) hN).trans_le jl₀,
        sub_pos.mp ((div_pos (mul_pos hc (by exact_mod_cast appendixFarIndex_pos j)) hN).trans_le jrp₀)⟩
    have hgap : modelAngle β j-modelAngle β i=π*d/N := appendix_modelAngle_sub β i j
    have hmono : modelAngle β i<modelAngle β j := sub_pos.mp (hgap.symm ▸ div_pos (mul_pos pi_pos hd) hN)
    have hml : A*d/N≤modelAngle β j-modelAngle β i := by
      rw [hgap]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAπ hd.le) hN.le
    have hmu : modelAngle β j-modelAngle β i≤B*d/N := by
      rw [hgap]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hπB hd.le) hN.le
    obtain ⟨hmL,hmU⟩ := hb him hjm hmono il₀ iu₀ jl₀ ju₀ irp₀ iru₀ jrp₀ jru₀ hml hmu
    have htrue : |z i-z j|=cos (edgeAngle hβ i)-cos (edgeAngle hβ j) := by
      rw [abs_of_pos (sub_pos.mpr ((articleNodes β hβ (n+1)).strictAnti hij)),
        (edgeAngle_properties hβ i).2,(edgeAngle_properties hβ j).2]
    have hmod : |z₀ i-z₀ j|=(1-epsilon β n)*(cos (modelAngle β i)-cos (modelAngle β j)) := by
      rw [abs_of_pos (sub_pos.mpr ((shiftedNodes hβ n).strictAnti hij)),
        shiftedNodes_value_cos hβ i,shiftedNodes_value_cos hβ j]
      ring
    have hClo : P/2 ≤ P := by linarith only [hP]
    have hCup : Q ≤ U*Q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1≤U from le_add_of_nonneg_right (abs_nonneg _)) hQ.le
    obtain ⟨hplo,hpup⟩ := affine_cosine_gap_scale hβ n
    have H : 0≤cos (modelAngle β i)-cos (modelAngle β j) :=
      (mul_nonneg hP.le hr).trans hmL
    rw [htrue,hmod]
    refine ⟨(mul_le_mul_of_nonneg_right hClo hr).trans htrueL,
      htrueU.trans (mul_le_mul_of_nonneg_right hCup hr),?_,?_⟩
    · calc
        _ = (1/2)*(P*r) := by ring
        _ ≤ _ := mul_le_mul hplo hmL (mul_nonneg hP.le hr) (sub_nonneg.mpr (epsilon_lt_one hβ).le)
    · calc
        _ ≤ U*(Q*r) := mul_le_mul hpup hmU H hU.le
        _ = _ := by ring
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hordered i j h
  · have H := hordered j i h
    simpa only [appendixNodePairScale_comm j i,abs_sub_comm ((articleNodes β hβ (n+1)).value j)
      ((articleNodes β hβ (n+1)).value i),abs_sub_comm ((shiftedNodes hβ n).value j)
      ((shiftedNodes hβ n).value i)] using H

end
end PersymmetricExtremals
