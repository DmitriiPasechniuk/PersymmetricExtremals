import PersymmetricExtremals.Jacobi.AppendixChristoffelLocalRates
import PersymmetricExtremals.Jacobi.AppendixChristoffelCutoffRates

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- A far-node pointwise bound and a full square mass bound control the weighted
cutoff-factor error at the target nodes, for either trial polynomial. -/
theorem appendix_christoffel_weight_factor_mass_error {β : ℝ} (hβ : -1<β) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ n m : ℕ, 0<m → m≤n+1 →
      ∀ P : ℝ[X], ∀ F S Λ : ℝ, 0≤F → 0≤S → 0≤Λ →
      let N := (n:ℝ)+1
      let I := appendixChristoffelCentral hβ n
      let u (i : Fin (n+1)) := appendixPolynomialWeight hβ i*
        (P.eval ((articleNodes β hβ (n+1)).value i))^2
      (∀ i∉I, u i≤F*Λ/(N*m)) → (∑ i, u i)≤S*Λ →
      (∑ i, u i*|appendixCutoffWeightFactor hβ i-1|)≤(A*F+B*S)*Λ/(N*m) := by
  obtain ⟨A,hA,hSum⟩ := appendix_cutoff_factor_error_sum hβ
  obtain ⟨B,hB,hRates⟩ := appendix_cutoff_weight_bounds hβ
  refine ⟨A,B,hA,hB,?_⟩
  intro n m hm hmN P F S Λ hF hS hΛ N I u hFar hMass
  let J : Finset (Fin (n+1)) := Finset.univ.filter fun i => i∉I
  let t (i : Fin (n+1)) := |appendixCutoffWeightFactor hβ i-1|
  have hN₁ : 1≤N := by unfold N; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hmN' : (m:ℝ)≤N := by unfold N; exact_mod_cast hmN
  have hn : 0<N*m := mul_pos hN hmR
  have hLog : log N≤N := (log_le_sub_one_of_pos hN).trans (sub_le_self _ zero_le_one)
  have ht (i : Fin (n+1)) (hi : i∈I) : t i≤B/(N*m) := by
    have hLoc := (appendix_mem_christoffel_central hβ).1 hi
    calc
      _ ≤ B*log N/N^3 := (hRates n i).1 hLoc
      _ ≤ B*N/N^3 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLog hB.le) (by positivity)
      _ = B/N^2 := by field_simp [hN.ne']
      _ ≤ _ := div_le_div_of_nonneg_left hB.le hn
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hmN' hN.le)
  have hu (i : Fin (n+1)) : 0≤u i := mul_nonneg (appendix_christoffel_weight_pos hβ i).le (sq_nonneg _)
  have hI : (∑ i ∈ I, u i)≤S*Λ := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ I) (fun i _ _ => hu i)).trans hMass
  have hJ : (∑ i ∈ J, t i)≤A := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ J) (fun i _ _ => abs_nonneg _)).trans (hSum n)
  have hCenter : (∑ i ∈ I, u i*t i)≤(B/(N*m))*(S*Λ) := by
    calc
      _ ≤ ∑ i ∈ I, (B/(N*m))*u i := Finset.sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (ht i hi) (hu i)).trans_eq (mul_comm _ _)
      _ = (B/(N*m))*(∑ i ∈ I, u i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hI (by positivity)
  have hOff : (∑ i ∈ J, u i*t i)≤(F*Λ/(N*m))*A := by
    calc
      _ ≤ ∑ i ∈ J, (F*Λ/(N*m))*t i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hFar i (Finset.mem_filter.mp hi).2) (abs_nonneg _)
      _ = (F*Λ/(N*m))*(∑ i ∈ J, t i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)
  have hSplit : (∑ i : Fin (n+1), u i*t i)=(∑ i ∈ I, u i*t i)+(∑ i ∈ J, u i*t i) := by
    simpa only [J,Finset.filter_mem_eq_inter,Finset.univ_inter] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i∈I) (fun i => u i*t i)).symm
  change (∑ i : Fin (n+1), u i*t i)≤_
  rw [hSplit]
  exact (add_le_add hCenter hOff).trans_eq (by ring)

end
end PersymmetricExtremals
