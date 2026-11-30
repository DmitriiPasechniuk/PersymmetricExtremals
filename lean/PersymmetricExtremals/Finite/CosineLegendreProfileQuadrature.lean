import PersymmetricExtremals.Finite.CosineLegendreProfileEndpoints
import PersymmetricExtremals.Finite.CosineLegendreEndpointSum
import PersymmetricExtremals.Finite.CosineLegendreEdgeBounds

namespace PersymmetricExtremals.Finite.CosineModel

open Real Set MeasureTheory
open Chains.SineContinuum Chains.SineContinuum.LegendreForm
noncomputable section

variable {β : ℝ}

theorem legendreInner_integral_partition (hβ : -1 < β) (n : ℕ) (hn : 0 < n) :
    let a := (legendreShift β+1/2)*legendreStep β n
    (∑ m ∈ legendreInteriorVertices n,
      ∫ s in legendreBoundary β n m.val..legendreBoundary β n (m.val+1), (angularDensity s)^2) =
      ∫ s in a..(π-a), (angularDensity s)^2 := by
  dsimp only
  let b := legendreBoundary β n
  let F (s : ℝ) := (angularDensity s)^2
  let a := (legendreShift β+1/2)*legendreStep β n
  have hi (k : ℕ) (hk : k ∈ Finset.Ico 1 n) : IntervalIntegrable F volume (b k) (b (k+1)) := by
    have hk' := Finset.mem_Ico.mp hk
    let m : Fin (n+1) := ⟨k,Nat.lt_succ_of_lt hk'.2⟩
    have h := legendreBoundary_outerBounds hβ m
    have hz := legendreBoundary_atNode hβ m m
    have hle : b k ≤ b (k+1) := ((hz.1.mpr le_rfl).trans (hz.2.mpr le_rfl)).le
    exact (angularDensity_sq_continuousOn.mono (Icc_subset_Icc h.1 h.2)).intervalIntegrable_of_Icc hle
  have hset : (Finset.univ : Finset (Fin (n+1))).filter (fun m => 1 ≤ m.val ∧ m.val < n) =
      legendreInteriorVertices n := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,legendreInteriorVertices_mem]
    omega
  have hset' : (Finset.range (n+1)).filter (fun m => 1 ≤ m ∧ m < n) = Finset.Ico 1 n := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  have h₁ : b 1=a := by
    unfold b legendreBoundary
    rw [ite_eq_right (by omega),ite_eq_left (show 1 ≤ n from hn)]
    push_cast
    dsimp only [a]
    ring
  have hₙ : b n=π-a := by
    unfold b legendreBoundary
    rw [ite_eq_right hn.ne',ite_eq_left le_rfl,← legendreStep_mul hβ n]
    dsimp only [a]
    ring
  change (∑ m ∈ legendreInteriorVertices n, ∫ s in b m.val..b (m.val+1), F s) =
    ∫ s in a..(π-a), F s
  have H := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := F) (μ := volume) (a := b)
    (show 1 ≤ n from hn) (fun k hk => hi k (Finset.mem_Ico.mpr hk))
  rw [← hset,Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      if 1 ≤ m ∧ m < n then ∫ s in b m..b (m+1), F s else 0),
    ← Finset.sum_filter,hset',H,h₁,hₙ]

theorem legendreProfile_interior_square_sum (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      let h := legendreStep β n
      let a := (legendreShift β+1/2)*h
      |(∑ m ∈ legendreInteriorVertices n, (legendreProfile β n m)^2) -
        (1/h)*(∫ s in a..(π-a), (angularDensity s)^2)| ≤ C*h := by
  obtain ⟨A,hA,hA'⟩ := legendreProfile_cell_midpoint_bound
  refine ⟨A*(128*π),by positivity,?_⟩
  intro n hn
  dsimp only
  let h := legendreStep β n
  let a := (legendreShift β+1/2)*h
  let b := legendreBoundary β n
  let F (s : ℝ) := (angularDensity s)^2
  let P (m : Fin (n+1)) := (legendreProfile β n m)^2
  let I := legendreInteriorVertices n
  let D (m : Fin (n+1)) := (∫ s in b m.val..b (m.val+1), F s)-h*P m
  let T (m : Fin (n+1)) :=
    (legendreLog (min ((m.val:ℝ)+1) ((n:ℝ)+1-(m.val:ℝ))*h))^2
  have hh : 0 < h := legendreStep_pos hβ n
  have hD : (∑ m ∈ I, D m)=(∫ s in a..(π-a), F s)-h*(∑ m ∈ I, P m) := by
    have hpart : (∑ m ∈ I, ∫ s in b m.val..b (m.val+1), F s) =
        ∫ s in a..(π-a), F s := legendreInner_integral_partition hβ n hn
    simp only [D,Finset.sum_sub_distrib,← Finset.mul_sum,hpart]
  have hb : |∑ m ∈ I, D m| ≤ (A*(128*π))*h^2 := by
    calc
      _ ≤ ∑ m ∈ I, |D m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ I, (A*h^3)*T m := by
        apply Finset.sum_le_sum
        intro m hm
        obtain ⟨h₀,hₙ⟩ := (legendreInteriorVertices_mem m).mp hm
        exact hA' hβ n m h₀ hₙ
      _ = (A*h^2)*(h*(∑ m ∈ I, T m)) := by rw [← Finset.mul_sum]; ring
      _ ≤ (A*h^2)*(128*π) := mul_le_mul_of_nonneg_left
        (legendreProfile_log_sum_le hβ n hn I) (by positivity)
      _ = _ := by ring
  change |(∑ m ∈ I, P m)-(1/h)*(∫ s in a..(π-a), F s)| ≤ _
  rw [hD,abs_sub_comm] at hb
  let U := ∫ s in a..(π-a), F s
  have hCancel : ((1/h)*U)*h=U := by
    calc
      _ = (h*(1/h))*U := by ring
      _ = _ := by rw [mul_one_div,div_self hh.ne',one_mul]
  have hEq : ((∑ m ∈ I, P m)-(1/h)*U)*h=h*(∑ m ∈ I, P m)-U := by
    rw [sub_mul,hCancel,mul_comm _ h]
  change |h*(∑ m ∈ I, P m)-U| ≤ _ at hb
  rw [← hEq,abs_mul,abs_of_pos hh] at hb
  have H := (le_div_iff₀ hh).mpr hb
  refine H.trans_eq ?_
  change (A*(128*π))*h^2/h=(A*(128*π))*h
  field_simp [hh.ne']

theorem legendreProfile_sample_square_sum (hβ : -1 < β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n →
      |(∑ m : Fin (n+1), (legendreProfile β n m)^2)-shiftedSize β (n+1)*cSin| ≤
        C*legendreStep β n := by
  obtain ⟨A,hA,hA'⟩ := legendreProfile_interior_square_sum hβ
  obtain ⟨B,hB,hB'⟩ := legendreProfile_endpoints hβ
  let C := A+4*B*(32*π)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n hn
  let h := legendreStep β n
  let v := legendreShift β
  let N := shiftedSize β (n+1)
  let a := (v+1/2)*h
  let d := log ((n:ℝ)+1)
  let F (s : ℝ) := (angularDensity s)^2
  let g (m : Fin (n+1)) := (legendreProfile β n m)^2
  let I := legendreInteriorVertices n
  have hh : 0 < h := legendreStep_pos hβ n
  have hv : 0 < v := legendreShift_pos hβ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ π-a := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have ht := mul_le_mul_of_nonneg_right (show 2*(v+1/2) ≤ (n:ℝ)+2*v by linarith only [hn']) hh.le
    rw [legendreStep_mul hβ n] at ht
    dsimp only [a]
    linarith only [ht]
  have haπ : π-a ≤ π := sub_le_self _ ha
  have hx (u w : ℝ) (h₀ : 0≤u) (h₁ : u≤w) (h₂ : w≤π) :
      IntervalIntegrable F volume u w :=
    (angularDensity_sq_continuousOn.mono (Icc_subset_Icc h₀ h₂)).intervalIntegrable_of_Icc h₁
  have H₀ := hx 0 a le_rfl ha (ha'.trans haπ)
  have H₁ := hx a (π-a) ha ha' haπ
  have H₂ := hx (π-a) π (ha.trans ha') haπ le_rfl
  have hInt₁ := intervalIntegral.integral_add_adjacent_intervals H₀ H₁
  have hInt₂ := intervalIntegral.integral_add_adjacent_intervals (H₀.trans H₁) H₂
  have hTot : (∫ s in 0..a, F s)+(∫ s in a..(π-a), F s)+(∫ s in (π-a)..π, F s)=π*cSin := by
    rw [hInt₁,hInt₂]
    exact angularDensity_sq_integral
  have hbnd := hB' n hn
  have hG₀ : g 0 ≤ B*h^2*d^2 := hbnd.1
  have hG₁ : g (Fin.last n) ≤ B*h^2*d^2 := hbnd.2.1
  have hJ₀ : (∫ s in 0..a,F s) ≤ B*h^3*d^2 := hbnd.2.2.1
  have hJ₁ : (∫ s in (π-a)..π,F s) ≤ B*h^3*d^2 := hbnd.2.2.2
  have hJ₀' : 0 ≤ ∫ s in 0..a,F s := intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  have hJ₁' : 0 ≤ ∫ s in (π-a)..π,F s := intervalIntegral.integral_nonneg haπ (fun _ _ => sq_nonneg _)
  have hne : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro he
    exact hn.ne' (congrArg Fin.val he).symm
  have hg (m : Fin (n+1)) : g m=
      (if m∈I then g m else 0)+(if m=0 then g m else 0)+(if m=Fin.last n then g m else 0) := by
    by_cases hm : m=0 ∨ m=Fin.last n
    · rcases hm with rfl | rfl
      · simp [I,legendreInteriorVertices_mem,hne]
      · simp [I,legendreInteriorVertices_mem,hne.symm]
    · have h₀ : m≠0 := fun h => hm (Or.inl h)
      have h₁ : m≠Fin.last n := fun h => hm (Or.inr h)
      have hl : 0 < m.val := by
        by_contra! ht
        have he : m.val=0 := by omega
        exact h₀ (Fin.ext he)
      have hu : m.val < n := by
        by_contra! ht
        have he : m.val=n := by have := m.isLt; omega
        exact h₁ (Fin.ext he)
      simp [I,legendreInteriorVertices_mem,hl,hu,h₀,h₁]
  have hgsum : (∑ m : Fin (n+1), g m)=(∑ m ∈ I, g m)+g 0+g (Fin.last n) := by
    have he : (∑ m : Fin (n+1), if m∈I then g m else 0)=∑ m ∈ I, g m := by
      rw [← Finset.sum_filter]
      congr 1
      ext m
      simp
    calc
      _ = ∑ m : Fin (n+1),
          ((if m∈I then g m else 0)+(if m=0 then g m else 0)+(if m=Fin.last n then g m else 0)) :=
        Finset.sum_congr rfl (fun m _ => hg m)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he]; simp
  have hN : N*h=π := by
    unfold N
    rw [← beta_size]
    exact size_mul_step (by norm_num) (betaRight_pos hβ)
  let T := (∑ m ∈ I, g m)-(1/h)*(∫ s in a..(π-a), F s)
  let R := g 0+g (Fin.last n)-(1/h)*((∫ s in 0..a,F s)+(∫ s in (π-a)..π,F s))
  have hT : |T|≤A*h := hA' n hn
  have hR : |R|≤4*B*h^2*d^2 := by
    dsimp only [R]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0≤g 0+g (Fin.last n) from add_nonneg (sq_nonneg _) (sq_nonneg _)),
      abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hh.le) (add_nonneg hJ₀' hJ₁'))]
    have H := mul_le_mul_of_nonneg_left (add_le_add hJ₀ hJ₁) (one_div_nonneg.mpr hh.le)
    have he : (1/h)*(B*h^3*d^2+B*h^3*d^2)=2*B*h^2*d^2 := by field_simp [hh.ne']; ring
    rw [he] at H
    nlinarith only [hG₀,hG₁,H]
  have hN' : (1/h)*(π*cSin)=N*cSin := by
    rw [← hN]
    field_simp [hh.ne']
  have he : ((∑ m : Fin (n+1), g m)-N*cSin)=T+R := by
    rw [hgsum,← hN',← hTot]
    dsimp only [T,R]
    ring
  change |((∑ m : Fin (n+1), g m)-N*cSin)|≤C*h
  rw [he]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ A*h+4*B*h^2*d^2 := add_le_add hT hR
    _ = A*h+(4*B*h)*(h*d^2) := by ring
    _ ≤ A*h+(4*B*h)*(32*π) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (legendre_log_sq_size_le hβ n) (by positivity))
    _ = _ := by dsimp only [C]; ring

theorem legendreProfile_normalized_grid (hβ : -1 < β) (n : ℕ) :
    let N := shiftedSize β (n+1)
    let v := legendreShift β
    (∀ i : Fin (n+1), legendreNode β n i/π=((i.val:ℝ)+v)/N ∧
      legendreNode β n i.rev/π=1-legendreNode β n i/π) ∧
    (∀ m : Fin n, legendreNode β n m.succ/π-legendreNode β n m.castSucc/π=1/N) := by
  dsimp only
  let N := shiftedSize β (n+1)
  let v := legendreShift β
  let h := legendreStep β n
  have hN : 0 < N := by
    unfold N
    rw [← beta_size]
    exact size_pos (by norm_num) (betaRight_pos hβ)
  have hEq : N*h=π := by
    unfold N
    rw [← beta_size]
    exact size_mul_step (by norm_num) (betaRight_pos hβ)
  constructor
  · intro i
    constructor
    · change ((i.val:ℝ)+v)*h/π=((i.val:ℝ)+v)/N
      rw [← hEq]
      have hh : 0 < h := legendreStep_pos hβ n
      field_simp [hN.ne',hh.ne']
    · rw [legendreNode_rev hβ]
      field_simp [pi_ne_zero]
  · intro m
    rw [← sub_div,(legendreEdge_geometry hβ m).1,← hEq]
    have hh : 0 < h := legendreStep_pos hβ n
    change h/(N*h)=1/N
    field_simp [hN.ne',hh.ne']

end
end PersymmetricExtremals.Finite.CosineModel
