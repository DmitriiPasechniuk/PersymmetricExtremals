import PersymmetricExtremals.Jacobi.AppendixChristoffelModelRates
import PersymmetricExtremals.Jacobi.AppendixChristoffelWeightError
import PersymmetricExtremals.Jacobi.AppendixChristoffelCutoffRates

namespace PersymmetricExtremals

open Real Polynomial Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The error sum in the forward measure comparison on the model minimizer. -/
def appendixModelChristoffelWeightError {β : ℝ} (hβ : -1<β) (n m : ℕ) : ℝ :=
  let M₀ := shiftedModelMeasure hβ n
  let z₀ := (shiftedNodes hβ n).value
  let z := (articleNodes β hβ (n+1)).value
  let G := appendixSmoothedCutoffProduct hβ n
  let R := M₀.christoffelMinimizer m (z₀ 0)
  ∑ i : Fin (n+1), appendixPolynomialWeight hβ i*G (z₀ i)*
    ((appendixCutoffWeightFactor hβ i-1)*(R.eval (z i))^2+
      (R.eval (z i))^2-(R.eval (z₀ i))^2)

/-- A uniform upper bound on the smoothed cutoff at all points below one. -/
theorem appendix_christoffel_cutoff_uniform_upper {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ x≤1, appendixSmoothedCutoffProduct hβ n x≤C := by
  obtain ⟨D,hD,hRate⟩ := appendix_smoothed_cutoff_bound hβ
  refine ⟨1+D,by positivity,?_⟩
  intro n x hx
  let N := (n:ℝ)+1
  let G := appendixSmoothedCutoffProduct hβ n
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hF : (1+log N)/N^2≤1 := by
    apply (div_le_one (sq_pos_of_pos hN)).mpr
    nlinarith only [log_le_sub_one_of_pos hN,mul_nonneg hN.le (sub_nonneg.mpr hN₁)]
  have H := hRate n x hx
  have H' := mul_le_mul_of_nonneg_left hF hD.le
  rw [←mul_div_assoc,mul_one] at H'
  have h := H.trans H'
  linarith only [h,le_abs_self (G x-1),abs_nonneg (deriv G x),abs_nonneg (deriv (deriv G) x)]

/-- The forward error sum is of the order used in A.14. -/
theorem appendix_model_christoffel_weight_error {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∃ N₀≥(3:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let M := shiftedModelMeasure hβ n
      let y := M.node 0
      let Λ := M.christoffelValue m y
      |appendixModelChristoffelWeightError hβ n m|≤ C*Λ/(((n:ℝ)+1)*(m:ℝ)) := by
  obtain ⟨_,_,A,hA,N₁,hN₁,hMass⟩ := appendix_model_christoffel_mass_rates hβ
  obtain ⟨_,_,B,hB,N₂,hN₂,hShift⟩ := appendix_model_christoffel_squared_norm_shift hβ
  obtain ⟨D,hD,hUpper⟩ := appendix_christoffel_cutoff_uniform_upper hβ
  obtain ⟨E,F,hE,hF,hWeight⟩ := appendix_christoffel_weight_factor_mass_error hβ
  let C := D*((E*A+F*(1+B))+B)
  have hC : 0<C := by dsimp only [C]; positivity
  let N₀ := max N₁ N₂
  refine ⟨C,hC,N₀,hN₁.trans (le_max_left _ _),?_⟩
  intro n m hN₀ hm hmHalf
  let N := (n:ℝ)+1
  let M := shiftedModelMeasure hβ n
  let z₀ := (shiftedNodes hβ n).value
  let z := (articleNodes β hβ (n+1)).value
  let y := z₀ 0
  let Λ := M.christoffelValue m y
  let R := M.christoffelMinimizer m y
  let G := appendixSmoothedCutoffProduct hβ n
  let w (i : Fin (n+1)) := appendixPolynomialWeight hβ i
  let t (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
  let u (i : Fin (n+1)) := w i*(R.eval (z i))^2
  let q (i : Fin (n+1)) := w i*|(R.eval (z i))^2-(R.eval (z₀ i))^2|
  have hN : 0<N := by dsimp only [N]; positivity
  have hm₀ : (0:ℝ)<m := by exact_mod_cast hm
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hN' : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hNm : (1:ℝ)≤N*(m:ℝ) := by simpa only [one_mul] using mul_le_mul hN' hm₁ zero_le_one hN.le
  have hmN : m≤n+1 := by
    have h : (m:ℝ)≤N := by linarith only [hmHalf,hN₁.trans ((le_max_left N₁ N₂).trans hN₀)]
    dsimp only [N] at h
    exact_mod_cast h
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  have hShift' : (∑ i, q i)≤B*Λ/(N*(m:ℝ)) := by
    obtain ⟨h₀,h₁⟩ := hShift n m ((le_max_right N₁ N₂).trans hN₀) hm hmHalf
    exact h₀.trans h₁
  have hFar (i : Fin (n+1)) (hi : i∉appendixChristoffelCentral hβ n) : u i≤A*Λ/(N*(m:ℝ)) := by
    obtain ⟨h₀,h₁,_,_⟩ := (hMass n m ((le_max_left N₁ N₂).trans hN₀) hm hmHalf i
      (z i) right_mem_uIcc).1 hi
    exact h₀.trans h₁
  have hW (i : Fin (n+1)) : 0<w i := (Finite.spectralWeights _ (betaModelFiber hβ n)).property.1 i
  have hW' (i : Fin (n+1)) : M.weight i=w i := (cosine_spectral_weights_shifted hβ i).symm
  have hNom : (∑ i, w i*(R.eval (z₀ i))^2)=Λ := by
    have h := M.christoffelMinimizer_norm hm hmN y
    change (∑ i, M.weight i*(R.eval (z₀ i))^2)=Λ at h
    simpa only [hW'] using h
  have hTotal : (∑ i, u i)≤(1+B)*Λ := by
    calc
      _ ≤ ∑ i, (w i*(R.eval (z₀ i))^2+q i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := le_abs_self ((R.eval (z i))^2-(R.eval (z₀ i))^2)
        have H : (R.eval (z i))^2≤(R.eval (z₀ i))^2+
            |(R.eval (z i))^2-(R.eval (z₀ i))^2| := by linarith only [h]
        exact (mul_le_mul_of_nonneg_left H (hW i).le).trans_eq (by dsimp only [q]; ring)
      _ ≤ Λ+B*Λ/(N*(m:ℝ)) := by
        rw [Finset.sum_add_distrib,hNom]
        exact add_le_add le_rfl hShift'
      _ ≤ _ := by
        have h := div_le_self (by positivity : 0≤B*Λ) hNm
        linarith only [h,show (1+B)*Λ=Λ+B*Λ by ring]
  have hWeight' : (∑ i, u i*|t i-1|)≤(E*A+F*(1+B))*Λ/(N*(m:ℝ)) :=
    hWeight n m hm hmN R A (1+B) Λ hA.le (by positivity) hΛ.le hFar hTotal
  have hG (i : Fin (n+1)) : 0<G (z₀ i) := appendix_smoothed_cutoff_all_sizes_pos hβ n (z₀ i)
  have hD' (i : Fin (n+1)) : G (z₀ i)≤D :=
    hUpper n (z₀ i) (appendix_christoffel_segment_nodes_le_one hβ i).1
  let V (i : Fin (n+1)) := w i*G (z₀ i)*
    ((t i-1)*(R.eval (z i))^2+(R.eval (z i))^2-(R.eval (z₀ i))^2)
  have hTerm (i : Fin (n+1)) : |V i|≤D*(u i*|t i-1|+q i) := by
    dsimp only [V]
    rw [show (t i-1)*(R.eval (z i))^2+(R.eval (z i))^2-(R.eval (z₀ i))^2=
      (t i-1)*(R.eval (z i))^2+((R.eval (z i))^2-(R.eval (z₀ i))^2) by ring,
      abs_mul,abs_of_nonneg (mul_nonneg (hW i).le (hG i).le)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg (hW i).le (hG i).le)).trans ?_
    rw [abs_mul (t i-1),abs_of_nonneg (sq_nonneg (R.eval (z i)))]
    have H := mul_le_mul_of_nonneg_right (hD' i)
      (show 0≤u i*|t i-1|+q i from add_nonneg
        (mul_nonneg (mul_nonneg (hW i).le (sq_nonneg _)) (abs_nonneg _))
        (mul_nonneg (hW i).le (abs_nonneg _)))
    exact H.trans_eq' (by dsimp only [q,u]; ring)
  change |∑ i, V i|≤C*Λ/(N*(m:ℝ))
  calc
    _ ≤ ∑ i, |V i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, D*(u i*|t i-1|+q i) := Finset.sum_le_sum (fun i _ => hTerm i)
    _ ≤ _ := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add hWeight' hShift') hD.le).trans_eq
        (by dsimp only [C]; ring)

end
end PersymmetricExtremals
