import PersymmetricExtremals.Finite.ChristoffelVariational
import PersymmetricExtremals.Jacobi.AppendixModelGroundGrowth

namespace PersymmetricExtremals

open Polynomial Real PersymmetricExtremals.Finite.CosineModel
noncomputable section

private theorem sum_increment (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j:ℝ)+1))=(m:ℝ)*((m:ℝ)+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

/-- The model Christoffel function at its top node is comparable to (m^{-2}). -/
theorem appendix_model_christoffel_baseline {β : ℝ} (hβ : -1<β) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ n m : ℕ, 0<m → m≤n+1 →
      (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let M := shiftedModelMeasure hβ n
      let y := (shiftedNodes hβ n).value 0
      a/(m:ℝ)^2≤M.christoffelValue m y ∧ M.christoffelValue m y≤b/(m:ℝ)^2 := by
  obtain ⟨a,b,ha,hb,hU⟩ := appendix_model_top_growth hβ
  refine ⟨b⁻¹,2/a,inv_pos_of_pos hb,div_pos zero_lt_two ha,?_⟩
  intro n m hm hmN hmHalf
  let M := shiftedModelMeasure hβ n
  let y := (shiftedNodes hβ n).value 0
  let p (j : ℕ) := (Finite.normalizedLeading M.reconstructed j).eval y
  let K := M.christoffelKernel m y y
  have hK : K=∑ j ∈ Finset.range m, (p j)^2 := by
    dsimp only [K]
    rw [M.christoffelKernel_sum]
    simp only [pow_two,p]
  have hM : 0<(m:ℝ) := by exact_mod_cast hm
  have hM₁ : 1≤(m:ℝ) := by exact_mod_cast hm
  have hBounds (j : ℕ) (hj : j∈Finset.range m) : a*((j:ℝ)+1)≤(p j)^2 ∧
      (p j)^2≤b*((j:ℝ)+1) := by
    let i : Fin (n+1) := ⟨j,(Finset.mem_range.mp hj).trans_le hmN⟩
    have hi : (i.val:ℝ)≤(m:ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    have H : Finite.normalizedLeading M.reconstructed j=shiftedModelPolynomial hβ n i :=
      Finite.normalizedLeading_eq_orthogonalPolynomial M i
    unfold p
    rw [H]
    exact ⟨(hU n i (hi.trans hmHalf)).1,(hU n i (hi.trans hmHalf)).2.1⟩
  have hUpper : K≤b*(m:ℝ)^2 := by
    rw [hK]
    calc
      _ ≤ ∑ j ∈ Finset.range m, b*((j:ℝ)+1) := Finset.sum_le_sum fun j hj => (hBounds j hj).2
      _ = b*((m:ℝ)*((m:ℝ)+1)/2) := by rw [←Finset.mul_sum,sum_increment]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hM₁,mul_nonneg hM.le (sub_nonneg.mpr hM₁)]) hb.le
  have hLower : a*(m:ℝ)^2/2≤K := by
    rw [hK]
    calc
      _ ≤ a*((m:ℝ)*((m:ℝ)+1)/2) := by nlinarith only [mul_nonneg ha.le hM.le]
      _ = ∑ j ∈ Finset.range m, a*((j:ℝ)+1) := by rw [←Finset.mul_sum,sum_increment]
      _ ≤ _ := Finset.sum_le_sum fun j hj => (hBounds j hj).1
  change b⁻¹/(m:ℝ)^2≤K⁻¹ ∧ K⁻¹≤(2/a)/(m:ℝ)^2
  have hP : 0<K := M.christoffelKernel_pos hm y
  constructor
  · rw [div_eq_mul_inv,←mul_inv]
    exact inv_anti₀ hP hUpper
  · exact (inv_anti₀ (by positivity : 0<a*(m:ℝ)^2/2) hLower).trans_eq (by
      field_simp [ha.ne',hM.ne'])

end
end PersymmetricExtremals
