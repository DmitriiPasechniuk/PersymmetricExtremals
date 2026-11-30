import PersymmetricExtremals.Jacobi.AppendixChristoffelUpperErrors
import PersymmetricExtremals.Jacobi.AppendixChristoffelModelTaylor
import PersymmetricExtremals.Jacobi.AppendixChristoffelWeightTransfer
import PersymmetricExtremals.Finite.ChristoffelTrialNormalization
import PersymmetricExtremals.Jacobi.AppendixWeightUniformDetails

namespace PersymmetricExtremals

open Real Polynomial PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The forward comparison on the affine cosine Christoffel minimizer. -/
theorem appendix_christoffel_upper {β : ℝ} (hβ : -1<β) :
    ∃ C U : ℝ, 0<C ∧ 0<U ∧ ∃ N₀≥(4:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M₀ := shiftedModelMeasure hβ n
      let M := appendixTargetMeasure hβ n
      let y := M₀.node 0
      let z := M.node 0
      let Λ₀ := M₀.christoffelValue m y
      let Λ := M.christoffelValue m z
      let R := M₀.christoffelMinimizer m y
      let G := appendixSmoothedCutoffProduct hβ n
      let c := (appendixRawMass hβ n)⁻¹
      let J := ∑ i : Fin (n+1), appendixPolynomialWeight hβ i*G (M₀.node i)*(R.eval (M₀.node i))^2
      let E := appendixModelChristoffelWeightError hβ n m
      M.polynomialSquareMass R=c*J+c*E ∧
      (∑ i : Fin (n+1), |appendixCutoffWeightFactor hβ i-1|)≤C ∧
      (∀ i∈appendixChristoffelCentral hβ n, |appendixCutoffWeightFactor hβ i-1|≤C*log N/N^3) ∧
      |E|≤C*Λ₀/(N*(m:ℝ)) ∧ |J-G y*Λ₀|≤C*Λ₀*log N/(N^2*(m:ℝ)) ∧
      |(R.eval z)^2-1|≤C/N^2 ∧
      Λ≤c*G y*Λ₀*(1+C/(N*(m:ℝ))) ∧ Λ≤U/(m:ℝ)^2 := by
  obtain ⟨A,hA,N₁,_,hWeight⟩ := appendix_model_christoffel_weight_error hβ
  obtain ⟨B,hB,hTaylor⟩ := appendix_model_christoffel_cutoff_taylor hβ
  obtain ⟨_,_,_,D,_,_,_,hD,N₂,_,_,hTop⟩ := appendix_model_christoffel_top_node_shift hβ
  obtain ⟨d,hd,hLower⟩ := appendix_smoothed_cutoff_uniform_lower hβ
  obtain ⟨g,hg,hUpper⟩ := appendix_christoffel_cutoff_uniform_upper hβ
  obtain ⟨V,_,hNorm⟩ := appendix_weight_normalizer_bound hβ
  obtain ⟨_,L,_,hL,hValue⟩ := appendix_model_christoffel_baseline hβ
  obtain ⟨S,hS,hSum⟩ := appendix_cutoff_factor_error_sum hβ
  obtain ⟨T,hT,hFactors⟩ := appendix_cutoff_weight_bounds hβ
  let a := (A+B)/d
  let b := 10*D
  let C := a+b+a*b+A+B+3*D+S+T
  let U := exp V*g*L*(1+C)
  let N₀ := max (max N₁ N₂) (max 4 (2*D+1))
  have ha : 0<a := by dsimp only [a]; positivity
  have hb : 0<b := by dsimp only [b]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  have hU : 0<U := by dsimp only [U]; positivity
  have hC₀ : a+b+a*b≤C := by dsimp only [C]; linarith only [hA,hB,hD,hS,hT]
  have hAC : A≤C := by dsimp only [C]; nlinarith only [ha,hb,hB,hD,hS,hT,mul_nonneg ha.le hb.le]
  have hBC : B≤C := by dsimp only [C]; nlinarith only [ha,hb,hA,hD,hS,hT,mul_nonneg ha.le hb.le]
  have hDC : 3*D≤C := by dsimp only [C]; nlinarith only [ha,hb,hA,hB,hS,hT,mul_nonneg ha.le hb.le]
  have hSC : S≤C := by dsimp only [C]; nlinarith only [ha,hb,hA,hB,hD,hT,mul_nonneg ha.le hb.le]
  have hTC : T≤C := by dsimp only [C]; nlinarith only [ha,hb,hA,hB,hD,hS,mul_nonneg ha.le hb.le]
  have hN₀ : 4≤N₀ := (le_max_left 4 (2*D+1)).trans (le_max_right _ _)
  refine ⟨C,U,hC,hU,N₀,hN₀,?_⟩
  intro n m hn hm hHalf
  let N := (n:ℝ)+1
  let M₀ := shiftedModelMeasure hβ n
  let M := appendixTargetMeasure hβ n
  let y := M₀.node 0
  let z := M.node 0
  let Λ₀ := M₀.christoffelValue m y
  let Λ := M.christoffelValue m z
  let R := M₀.christoffelMinimizer m y
  let G := appendixSmoothedCutoffProduct hβ n
  let c := (appendixRawMass hβ n)⁻¹
  let J := ∑ i : Fin (n+1), appendixPolynomialWeight hβ i*G (M₀.node i)*(R.eval (M₀.node i))^2
  let E := appendixModelChristoffelWeightError hβ n m
  let q := N*(m:ℝ)
  have hN₄ : 4≤N := hN₀.trans hn
  have hN₁' : 1≤N := (by norm_num : (1:ℝ)≤4).trans hN₄
  have hN : 0<N := zero_lt_one.trans_le hN₁'
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hm' : m≤n := by
    have H : (m:ℝ)≤(n:ℝ) := by
      dsimp only [N] at hN₄
      linarith only [hHalf,hN₄]
    exact_mod_cast H
  have hmN : m≤n+1 := hm'.trans (Nat.le_succ _)
  have hmN' : (m:ℝ)≤N := by dsimp only [N]; exact_mod_cast hmN
  have hq₁ : 1≤q := by simpa only [one_mul] using mul_le_mul hN₁' hm₁ zero_le_one hN.le
  have hq : 0<q := zero_lt_one.trans_le hq₁
  have hqN : q≤N^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_left hmN' hN.le
  have hLog : 0≤log N := log_nonneg hN₁'
  have hLogN : log N≤N := (log_le_sub_one_of_pos hN).trans (sub_le_self _ zero_le_one)
  have hc : 0<c := inv_pos_of_pos (appendix_raw_mass_pos hβ n)
  have hΛ₀ : 0<Λ₀ := inv_pos_of_pos (M₀.christoffelKernel_pos hm y)
  have hy : y≤1 := (appendix_christoffel_segment_nodes_le_one hβ (0:Fin (n+1))).1
  have hG₀ : d≤G y := hLower n y hy
  have hG : 0<G y := hd.trans_le hG₀
  have hG₁ : G y≤g := hUpper n y hy
  have hc₁ : c≤exp V := (hNorm n).2.1
  have hModel : Λ₀≤L/(m:ℝ)^2 := (hValue n m hm hmN hHalf).2
  have hExact : M.polynomialSquareMass R=c*J+c*E := appendix_christoffel_norm_forward hβ R
  have hE : |E|≤A*Λ₀/q := hWeight n m ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)) hm hHalf
  have hJ : |J-G y*Λ₀|≤B*Λ₀*log N/(N^2*(m:ℝ)) := hTaylor n m hm hm' hHalf
  have hJ' : |J-G y*Λ₀|≤B*Λ₀/q := by
    calc
      _ ≤ B*Λ₀*log N/(N^2*(m:ℝ)) := hJ
      _ ≤ B*Λ₀*N/(N^2*(m:ℝ)) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLogN (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [q]
        field_simp [hN.ne', (zero_lt_one.trans_le hm₁).ne']
  have hMass : M.polynomialSquareMass R≤c*G y*Λ₀*(1+a/q) := by
    have hA' : J+E≤G y*Λ₀+(A+B)*Λ₀/q := by
      have h₁ := (le_abs_self _).trans hE
      have h₂ := (le_abs_self _).trans hJ'
      linarith only [h₁,h₂,show (A+B)*Λ₀/q=A*Λ₀/q+B*Λ₀/q by ring]
    have hB' : A+B≤G y*a := (mul_le_mul_of_nonneg_right hG₀ ha.le).trans_eq' (by
      dsimp only [a]
      field_simp [hd.ne'])
    have hSum' : J+E≤G y*Λ₀+(G y*a)*Λ₀/q := hA'.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hΛ₀.le) hq.le))
    calc
      _ = c*(J+E) := by rw [hExact,mul_add]
      _ ≤ c*(G y*Λ₀+(G y*a)*Λ₀/q) := mul_le_mul_of_nonneg_left hSum' hc.le
      _ = _ := by ring
  let e := D/N^2
  have he : 0≤e := div_nonneg hD.le (sq_nonneg _)
  have he₁ : e≤1/2 := by
    have H : 2*D+1≤N := (le_max_right 4 (2*D+1)).trans ((le_max_right _ _).trans hn)
    apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
    nlinarith only [H,mul_nonneg hN.le (sub_nonneg.mpr hN₁')]
  have hEval : |R.eval z-1|≤e := by
    have H := hTop n m ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)) hm hHalf
    have hM : R.eval y=1 := M₀.christoffelMinimizer_value hm y
    have hGap : |R.eval z-R.eval y|≤e := H.2.1.trans H.2.2
    rwa [hM] at hGap
  have hSquare : |(R.eval z)^2-1|≤3*D/N^2 := by
    have H : |R.eval z+1|≤3 := by
      calc
        _ = |(R.eval z-1)+2| := by ring_nf
        _ ≤ |R.eval z-1|+|(2:ℝ)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
          linarith only [hEval,he₁]
    rw [show (R.eval z)^2-1=(R.eval z-1)*(R.eval z+1) by ring,abs_mul]
    exact (mul_le_mul hEval H (abs_nonneg _) he).trans_eq (by dsimp only [e]; ring)
  have hTrial := M.christoffel_le_trial_mass_of_value_near_one hm hmN z R
    (M₀.christoffelMinimizer_degree hm y) he he₁ hEval
  have hFactor : 1+10*e≤1+b/q := by
    apply add_le_add le_rfl
    exact (show 10*e=b/N^2 by dsimp only [e,b]; ring).le.trans
      (div_le_div_of_nonneg_left hb.le hq hqN)
  have hFactor₂ : (1+b/q)*(1+a/q)≤1+C/q := by
    have H : a*b/q≤a*b := div_le_self (by positivity) hq₁
    have H' := div_le_div_of_nonneg_right H hq.le
    have hProduct : (1+b/q)*(1+a/q)=1+(a+b)/q+(a*b/q)/q := by ring
    rw [hProduct]
    calc
      _ ≤ 1+(a+b)/q+(a*b)/q := add_le_add le_rfl H'
      _ = 1+(a+b+a*b)/q := by ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hC₀ hq.le)
  have hResult : Λ≤c*G y*Λ₀*(1+C/q) := by
    have hNom : 0≤M.polynomialSquareMass R := Finset.sum_nonneg
      (fun i _ => mul_nonneg (M.positive i).le (sq_nonneg _))
    calc
      _ ≤ (1+10*e)*M.polynomialSquareMass R := hTrial
      _ ≤ (1+b/q)*M.polynomialSquareMass R := mul_le_mul_of_nonneg_right hFactor hNom
      _ ≤ (1+b/q)*(c*G y*Λ₀*(1+a/q)) := mul_le_mul_of_nonneg_left hMass (by positivity)
      _ = c*G y*Λ₀*((1+b/q)*(1+a/q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hFactor₂ (by positivity)
  have hResult' : Λ≤U/(m:ℝ)^2 := by
    have H := mul_le_mul (mul_le_mul hc₁ hG₁ hG.le (exp_pos V).le) hModel
      hΛ₀.le (by positivity : 0≤exp V*g)
    have hQ : (1:ℝ)+C/q≤1+C := add_le_add le_rfl (div_le_self hC.le hq₁)
    exact hResult.trans ((mul_le_mul H hQ (by positivity) (by positivity)).trans_eq (by dsimp only [U]; ring))
  refine ⟨hExact,(hSum n).trans hSC,?_,?_,?_,?_,hResult,hResult'⟩
  · intro i hi
    exact ((hFactors n i).1 ((appendix_mem_christoffel_central hβ).1 hi)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTC hLog) (by positivity))
  · exact hE.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hΛ₀.le) hq.le)
  · exact hJ.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hΛ₀.le) hLog) (by positivity))
  · exact hSquare.trans (div_le_div_of_nonneg_right hDC (sq_nonneg _))

/-- The two forward bounds in the form used by the reverse comparison. -/
theorem appendix_christoffel_upper_bounds {β : ℝ} (hβ : -1<β) :
    ∃ C U : ℝ, 0<C ∧ 0<U ∧ ∃ N₀≥(4:ℝ), ∀ n m : ℕ,
      N₀≤(n:ℝ)+1 → 0<m → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M₀ := shiftedModelMeasure hβ n
      let M := appendixTargetMeasure hβ n
      let y := M₀.node 0
      let Λ₀ := M₀.christoffelValue m y
      let Λ := M.christoffelValue m (M.node 0)
      let G := appendixSmoothedCutoffProduct hβ n
      let c := (appendixRawMass hβ n)⁻¹
      Λ≤c*G y*Λ₀*(1+C/(N*(m:ℝ))) ∧ Λ≤U/(m:ℝ)^2 := by
  obtain ⟨C,U,hC,hU,N₀,hN₀,h⟩ := appendix_christoffel_upper hβ
  refine ⟨C,U,hC,hU,N₀,hN₀,fun n m hn hm hHalf => ?_⟩
  exact (h n m hn hm hHalf).2.2.2.2.2.2

end
end PersymmetricExtremals
