import PersymmetricExtremals.Finite.ChristoffelTrialNormalization
import PersymmetricExtremals.Jacobi.AppendixChristoffelCutoffTaylor
import PersymmetricExtremals.Jacobi.AppendixChristoffelReverseErrors
import PersymmetricExtremals.Jacobi.AppendixWeightNormalizationRate

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The reverse Christoffel comparison on the pair of measures, including
the exact reciprocal decomposition, its two errors and the weighted Taylor bound. -/
theorem appendix_christoffel_lower {β : ℝ} (hβ : -1<β)
    (hPolynomials : AppendixCanonicalChristoffelBounds hβ) {L : ℝ} (hL : 0<L) :
    ∃ C₁ C₂ D C : ℝ, 0<C₁ ∧ 0<C₂ ∧ 0<D ∧ 0<C ∧ ∃ N₀≥(3:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M₀ := shiftedModelMeasure hβ n
      let M := appendixTargetMeasure hβ n
      let z₀ := M₀.node
      let z := M.node
      let Λ := M.christoffelValue m (z 0)
      let Λ₀ := M₀.christoffelValue m (z₀ 0)
      let R := M.christoffelMinimizer m (z 0)
      let G := appendixSmoothedCutoffProduct hβ n
      let t (i : Fin (n+1)) := appendixCutoffWeightFactor hβ i
      let c := (appendixRawMass hβ n)⁻¹
      let J := ∑ i, M.weight i*(R.eval (z i))^2/(G (z i))
      let E₁ := ∑ i, appendixRawWeight hβ i*(R.eval (z i))^2*((G (z₀ i)*t i)⁻¹-(G (z i))⁻¹)
      let E₂ := ∑ i, appendixPolynomialWeight hβ i*((R.eval (z₀ i))^2-(R.eval (z i))^2)
      Λ≤L/(m:ℝ)^2 →
        M₀.polynomialSquareMass R=c⁻¹*J+E₁+E₂ ∧
        |E₁|≤C₁*Λ/(N*m) ∧ |E₂|≤C₂*Λ/(N*m) ∧
        |J-Λ/G (z₀ 0)|≤D*Λ*(1+log N)/(N^2*m) ∧
        Λ₀≤Λ*(1+C/(N*m))/(c*G (z₀ 0)) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,P,hP,hErrors⟩ := appendix_christoffel_reverse_errors hβ hPolynomials hL
  obtain ⟨D,hD,hTaylor⟩ := appendix_christoffel_inverse_taylor_rate hβ hPolynomials hL
  obtain ⟨a,b,A,E,ha,hb,hA,hE,Q,hQ,_,hTop⟩ := appendix_christoffel_top_node_shift hβ hPolynomials hL
  obtain ⟨F,hF,hNorm⟩ := appendix_weight_normalization_rate hβ
  obtain ⟨U,hU,hCutoff⟩ := appendix_smoothed_cutoff_bound hβ
  let B := (1+U)*(D+(1+F)*(C₁+C₂))
  let C := B+10*E+(10*E)*B
  have hB : 0<B := by unfold B; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C₁,C₂,D,C,hC₁,hC₂,hD,hC,max (max P Q) (2*E),hP.trans
    ((le_max_left P Q).trans (le_max_left _ _)),?_⟩
  intro n m hThreshold hm hmHalf N M₀ M z₀ z Λ Λ₀ R G t c J E₁ E₂ hUpper
  have hP' : P≤N := ((le_max_left P Q).trans (le_max_left _ _)).trans hThreshold
  have hQ' : Q≤N := ((le_max_right P Q).trans (le_max_left _ _)).trans hThreshold
  have hE' : 2*E≤N := (le_max_right _ _).trans hThreshold
  have hN₃ : 3≤N := hP.trans hP'
  have hN₁ : 1≤N := (by norm_num : (1:ℝ)≤3).trans hN₃
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hmR : (0:ℝ)<m := zero_lt_one.trans_le hm₁
  have hmN : m≤n := by
    have h : (m:ℝ)<(n:ℝ)+1 := by linarith only [hmHalf,hN₃]
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  have hmN' : (m:ℝ)≤N := by
    have h : (m:ℝ)≤n := by exact_mod_cast hmN
    linarith only [h]
  have hNm : 0<N*m := mul_pos hN hmR
  have hNm₁ : 1≤N*m := hN₁.trans (le_mul_of_one_le_right hN.le hm₁)
  have hNsq : N≤N^2 := by simpa only [pow_two] using le_mul_of_one_le_right hN.le hN₁
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm (z 0))
  have hc : 0<c := inv_pos_of_pos (appendix_raw_mass_pos hβ n)
  have hG : 0<G (z₀ 0) := appendix_smoothed_cutoff_all_sizes_pos hβ n (z₀ 0)
  have hρ : 0≤1+log N := add_nonneg zero_le_one (log_nonneg hN₁)
  have hρ' : 1+log N≤N := by linarith only [log_le_sub_one_of_pos hN]
  have hErr := hErrors n m hP' hm hmHalf hUpper
  have hE₁ : |E₁|≤C₁*Λ/(N*m) := hErr.1
  have hE₂ : |E₂|≤C₂*Λ/(N*m) := hErr.2
  have hT : |J-Λ/G (z₀ 0)|≤D*Λ*(1+log N)/(N^2*m) := hTaylor n m hm hmN hmHalf hUpper
  have hExact : M₀.polynomialSquareMass R=c⁻¹*J+E₁+E₂ :=
    appendix_christoffel_norm_reverse hβ R
  refine ⟨hExact,hE₁,hE₂,hT,?_⟩
  have hT' : |J-Λ/G (z₀ 0)|≤D*Λ/(N*m) := by
    calc
      _ ≤ D*Λ*(1+log N)/(N^2*m) := hT
      _ ≤ D*Λ*N/(N^2*m) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ' (mul_nonneg hD.le hΛ.le)) (by positivity)
      _ = _ := by field_simp [hN.ne',hmR.ne']
  have hJ : J≤Λ/G (z₀ 0)+D*Λ/(N*m) := by
    have h := (le_abs_self (J-Λ/G (z₀ 0))).trans hT'
    linarith only [h]
  have hcB : c≤1+F := by
    have h := (le_abs_self (c-1)).trans ((hNorm n).trans (div_le_self hF.le hN₁))
    linarith only [h]
  have hGB : G (z₀ 0)≤1+U := by
    have hLoc : z₀ 0≤1 := (shiftedNode_lt_one hβ (0:Fin (n+1))).le
    have h := hCutoff n (z₀ 0) hLoc
    change |G (z₀ 0)-1|+|deriv G (z₀ 0)|+|deriv (deriv G) (z₀ 0)|≤U*(1+log N)/N^2 at h
    have h' : U*(1+log N)/N^2≤U := (div_le_iff₀ (sq_pos_of_pos hN)).2
      (mul_le_mul_of_nonneg_left (hρ'.trans hNsq) hU.le)
    have h'' := le_abs_self (G (z₀ 0)-1)
    linarith only [h,h',h'',abs_nonneg (deriv G (z₀ 0)),abs_nonneg (deriv (deriv G) (z₀ 0))]
  have hBF : G (z₀ 0)*(D+c*(C₁+C₂))≤B := by
    unfold B
    exact mul_le_mul hGB (add_le_add (le_refl D) (mul_le_mul_of_nonneg_right hcB
      (add_nonneg hC₁.le hC₂.le))) (by positivity) (by positivity)
  let W := Λ/(c*G (z₀ 0))
  have hW : 0<W := div_pos hΛ (mul_pos hc hG)
  have hMass : M₀.polynomialSquareMass R≤W*(1+B/(N*m)) := by
    calc
      _ = c⁻¹*J+E₁+E₂ := hExact
      _ ≤ c⁻¹*(Λ/G (z₀ 0)+D*Λ/(N*m))+C₁*Λ/(N*m)+C₂*Λ/(N*m) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hc.le))
          ((le_abs_self E₁).trans hE₁)) ((le_abs_self E₂).trans hE₂)
      _ = W*(1+(G (z₀ 0)*(D+c*(C₁+C₂)))/(N*m)) := by
        unfold W
        field_simp [hc.ne',hG.ne',hN.ne',hmR.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl 1) (div_le_div_of_nonneg_right hBF hNm.le)) hW.le
  have hEval : |R.eval (z₀ 0)-1|≤E/N^2 := by
    have hAt : R.eval (z 0)=1 := M.christoffelMinimizer_value hm (z 0)
    have h := hTop n m hQ' hm hmHalf hUpper
    have hShift : |R.eval (z 0)-R.eval (z₀ 0)|≤E/N^2 := h.2.1.trans h.2.2
    rw [hAt,abs_sub_comm] at hShift
    exact hShift
  have hEvalSmall : E/N^2≤1/2 := (div_le_iff₀ (sq_pos_of_pos hN)).2 (by
    linarith only [hE',hNsq])
  have hVariational : Λ₀≤(1+10*(E/N^2))*M₀.polynomialSquareMass R :=
    M₀.christoffel_le_trial_mass_of_value_near_one hm (hmN.trans (Nat.le_succ n)) (z₀ 0) R
      (M.christoffelMinimizer_degree hm (z 0)) (by positivity) hEvalSmall hEval
  let η := 1/(N*m)
  have hη : 0≤η := by unfold η; positivity
  have hη₁ : η≤1 := (div_le_one hNm).2 hNm₁
  have hηSq : η^2≤η := by simpa only [pow_two] using mul_le_of_le_one_right hη hη₁
  have hScale : E/N^2≤E/(N*m) := div_le_div_of_nonneg_left hE.le hNm
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hmN' hN.le)
  have hProd : (1+10*(E/N^2))*(1+B/(N*m))≤1+C/(N*m) := by
    calc
      _ ≤ (1+10*(E/(N*m)))*(1+B/(N*m)) := mul_le_mul_of_nonneg_right
        (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hScale (by norm_num))) (by positivity)
      _ = 1+(B+10*E)*η+((10*E)*B)*η^2 := by unfold η; ring
      _ ≤ 1+(B+10*E)*η+((10*E)*B)*η :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hηSq (by positivity))
      _ = _ := by unfold C η; ring
  calc
    _ ≤ (1+10*(E/N^2))*M₀.polynomialSquareMass R := hVariational
    _ ≤ (1+10*(E/N^2))*(W*(1+B/(N*m))) := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = W*((1+10*(E/N^2))*(1+B/(N*m))) := by ring
    _ ≤ W*(1+C/(N*m)) := mul_le_mul_of_nonneg_left hProd hW.le
    _ = _ := by unfold W; ring

end
end PersymmetricExtremals
