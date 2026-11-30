import PersymmetricExtremals.Jacobi.AppendixGroundTransfer

/-!
# Intermediate steps of the ground-state transfer (Appendix A.6)

The model Christoffel kernel at the top node grows like `m²`, and the exact
difference in the ground-state transfer is of order `m/n`.
-/

namespace PersymmetricExtremals

noncomputable section

open PersymmetricExtremals.Finite PersymmetricExtremals.Finite.CosineModel

/-- The reciprocal of the model Christoffel function at its top node is of
  order `m²` in the admissible degree range. -/
theorem appendix_ground_kernel_growth {β : ℝ} (hβ : -1<β) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n m : ℕ, 0<m → m≤n+1 → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let M₀ := shiftedModelMeasure hβ n
      c*(m:ℝ)^2≤M₀.christoffelKernel m (M₀.node 0) (M₀.node 0) ∧
        M₀.christoffelKernel m (M₀.node 0) (M₀.node 0)≤C*(m:ℝ)^2 := by
  obtain ⟨l,L,hl,hL,hLambda⟩ := appendix_model_christoffel_baseline hβ
  refine ⟨L⁻¹,l⁻¹,inv_pos.2 hL,inv_pos.2 hl,fun n m h0 hm hHalf => ?_⟩
  intro M₀
  obtain ⟨hlo,hhi⟩ := hLambda n m h0 hm hHalf
  have hK := M₀.christoffelKernel_pos h0 (M₀.node 0)
  have hM : (0:ℝ)<(m:ℝ)^2 := by positivity
  change l/(m:ℝ)^2≤(M₀.christoffelKernel m (M₀.node 0) (M₀.node 0))⁻¹ at hlo
  change (M₀.christoffelKernel m (M₀.node 0) (M₀.node 0))⁻¹≤L/(m:ℝ)^2 at hhi
  constructor
  · have h := (inv_le_comm₀ hK (div_pos hL hM)).1 hhi
    rwa [inv_div,div_eq_inv_mul] at h
  · have h := (le_inv_comm₀ (div_pos hl hM) hK).1 hlo
    rwa [inv_div,div_eq_inv_mul] at h

/-- The exact difference in the ground-state transfer is `O(m/n)`; the bound
  uses `|e_m|, |e_{m+1}| ≤ C/(nm)` and applies above a size threshold where the
  factors `1 + e` stay away from zero. -/
theorem appendix_ground_difference_rate {β : ℝ} (hβ : -1<β) :
    ∃ C N₀ : ℝ, 0<C ∧ ∀ n : ℕ, N₀≤(n:ℝ)+1 → ∀ i : Fin (n+1), 0 < i.val → 2*i.val≤n →
      let e := appendixChristoffelError hβ n
      let u₀ := groundState (shiftedModel hβ n) (shiftedModelFiber hβ n).property.1
      let uₛ := groundState (persymmetricJacobi β hβ n).val (persymmetricJacobi β hβ n).property.1
      |(uₛ i)^2-(1+e 1)*(u₀ i)^2/(1+e (i.val+1))|≤C*(i.val:ℝ)/((n:ℝ)+1) := by
  obtain ⟨D,hD,hErr⟩ := appendix_christoffel_comparison hβ
  obtain ⟨_,K,_,hK,hGrow⟩ := appendix_ground_kernel_growth hβ
  refine ⟨12*K*D,2*D,by positivity,?_⟩
  intro n hN i hi hi2 e u₀ uₛ
  have hNp : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hm : (1:ℝ)≤(i.val:ℝ) := by exact_mod_cast hi
  have hmp : (0:ℝ)<(i.val:ℝ) := zero_lt_one.trans_le hm
  have hI : (2:ℝ)*(i.val:ℝ)≤n := by exact_mod_cast hi2
  let t := D/((n:ℝ)+1)
  have ht : t≤1/2 := by
    rw [div_le_iff₀ hNp]; linarith only [hN]
  have hb (m : ℕ) (hm0 : 0<m) (hmh : m≤(n+1)/2+1) (hmi : (i.val:ℝ)≤m) :
      |e m|≤D/(((n:ℝ)+1)*(i.val:ℝ)) := by
    refine (hErr n m hm0 hmh).trans ?_
    exact div_le_div_of_nonneg_left hD.le (mul_pos hNp hmp)
      (mul_le_mul_of_nonneg_left hmi hNp.le)
  have hei := hb i.val hi (by omega) le_rfl
  have hei1 := hb (i.val+1) (Nat.succ_pos _) (by omega) (by push_cast; linarith only)
  have hsmall : D/(((n:ℝ)+1)*(i.val:ℝ))≤t :=
    div_le_div_of_nonneg_left hD.le hNp (le_mul_of_one_le_right hNp.le hm)
  have he1 : |e 1|≤t := by
    have h := hErr n 1 one_pos (by omega)
    simpa only [Nat.cast_one,mul_one] using h
  obtain ⟨_,_,_,_,_,_,_,hDiff⟩ := groundTransfer_christoffel_exact hβ n
  have hEx := hDiff i hi
  simp only at hEx
  rw [hEx]
  set k := (shiftedModelMeasure hβ n).christoffelKernel i.val
    ((shiftedModelMeasure hβ n).node 0) ((shiftedModelMeasure hβ n).node 0)
  have hk0 : 0≤k := ((shiftedModelMeasure hβ n).christoffelKernel_pos hi _).le
  have hkK : k≤K*(i.val:ℝ)^2 := (hGrow n i.val hi (by omega) (by linarith only [hI])).2
  have hE : 1/2≤1+e i.val := by linarith only [(abs_le.1 (hei.trans hsmall)).1,ht]
  have hE' : 1/2≤1+e (i.val+1) := by linarith only [(abs_le.1 (hei1.trans hsmall)).1,ht]
  have hE₁ : 0≤1+e 1 := by linarith only [(abs_le.1 he1).1,ht]
  have hE₁' : 1+e 1≤3/2 := by linarith only [(abs_le.1 he1).2,ht]
  have hEp : 0<1+e i.val := by linarith only [hE]
  have hEp' : 0<1+e (i.val+1) := by linarith only [hE']
  have hDen : 1/4≤(1+e i.val)*(1+e (i.val+1)) :=
    (by norm_num : (1/4:ℝ)=(1/2)*(1/2)).le.trans (mul_le_mul hE hE' (by norm_num) hEp.le)
  have hDiffE : |e i.val-e (i.val+1)|≤2*(D/(((n:ℝ)+1)*(i.val:ℝ))) :=
    (abs_sub _ _).trans ((add_le_add hei hei1).trans_eq (by ring))
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hE₁,abs_of_nonneg hk0,abs_of_pos (mul_pos hEp hEp')]
  have hNum : (1+e 1)*k*|e i.val-e (i.val+1)|≤
      (3/2)*(K*(i.val:ℝ)^2)*(2*(D/(((n:ℝ)+1)*(i.val:ℝ)))) :=
    mul_le_mul (mul_le_mul hE₁' hkK hk0 (by norm_num)) hDiffE (abs_nonneg _) (by positivity)
  calc
    _ ≤ ((3/2)*(K*(i.val:ℝ)^2)*(2*(D/(((n:ℝ)+1)*(i.val:ℝ)))))/(1/4) :=
      div_le_div₀ (by positivity) hNum (by norm_num) hDen
    _ = _ := by field_simp; ring

end

end PersymmetricExtremals
