import PersymmetricExtremals.Jacobi.AppendixChristoffelCutoffRates
import PersymmetricExtremals.Jacobi.AppendixChristoffelCouplingBounds
import PersymmetricExtremals.Finite.ChristoffelTaylorTransfer

namespace PersymmetricExtremals

open Real Polynomial Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The direct cutoff Taylor estimate for the affine cosine minimizer. -/
theorem appendix_model_christoffel_cutoff_taylor {β : ℝ} (hβ : -1<β) :
    ∃ C > (0:ℝ), ∀ n m : ℕ, 0<m → m≤n → (m:ℝ)≤((n:ℝ)+1)/2+1 →
      let N := (n:ℝ)+1
      let M := shiftedModelMeasure hβ n
      let y := M.node 0
      let G := appendixSmoothedCutoffProduct hβ n
      let Λ := M.christoffelValue m y
      let R := M.christoffelMinimizer m y
      |(∑ i, appendixPolynomialWeight hβ i*G (M.node i)*(R.eval (M.node i))^2)-G y*Λ|≤
        C*Λ*log N/(N^2*(m:ℝ)) := by
  obtain ⟨D,hD,hCutoff⟩ := appendix_smoothed_cutoff_bound hβ
  obtain ⟨A,hA,hCoupling⟩ := appendix_christoffel_couplings hβ
  obtain ⟨_,U,_,hU,hGround⟩ := appendix_model_top_growth hβ
  obtain ⟨_,L,_,hL,hValue⟩ := appendix_model_christoffel_baseline hβ
  let K := 1+(log (2:ℝ))⁻¹
  have hK : 0<K := by dsimp only [K]; positivity [log_pos (by norm_num : (1:ℝ)<2)]
  refine ⟨A*(D*K)*(2*U)*(1+A)*L,by positivity,?_⟩
  intro n m hm hmN hDegree
  let N := (n:ℝ)+1
  let M := shiftedModelMeasure hβ n
  let y := M.node 0
  let G := appendixSmoothedCutoffProduct hβ n
  let Λ := M.christoffelValue m y
  let Dₙ := D*K*log N/N
  have hN : 0<N := by dsimp only [N]; positivity
  have hn : 1≤n := hm.trans_le hmN
  have hN₁ : 1<N := by
    change 1<(n:ℝ)+1
    linarith only [show (0:ℝ)<n by exact_mod_cast hn]
  have hLog : 0<log N := log_pos hN₁
  have hDₙ : 0<Dₙ := by dsimp only [Dₙ]; positivity
  have hScale : 1+log N≤K*log N := appendix_cutoff_log_scale hn
  have hm₁ : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hG : ContDiff ℝ 2 G := (appendix_smoothed_cutoff_contDiff_all_sizes hβ n).of_le (by simp)
  have hNodes (i : Fin (n+1)) : M.node i≤1 := (appendix_christoffel_segment_nodes_le_one hβ i).1
  have hy : y≤1 := hNodes 0
  have hSmall (x : ℝ) (hx : x≤1) : |deriv G x|+|deriv (deriv G) x|≤Dₙ/N := by
    have H := hCutoff n x hx
    have h := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hD.le) (sq_nonneg N))
    have h' : D*(K*log N)/N^2=Dₙ/N := by dsimp only [Dₙ]; field_simp [hN.ne']
    have H' : |G x-1|+|deriv G x|+|deriv (deriv G) x|≤Dₙ/N :=
      H.trans (h.trans_eq h')
    linarith only [H',abs_nonneg (G x-1)]
  have hFirst : |deriv G y|≤Dₙ/N := by
    have H := hSmall y hy
    linarith only [H,abs_nonneg (deriv (deriv G) y)]
  have hSecond (x : ℝ) (hx : x<1) : |deriv (deriv G) x|≤Dₙ/N := by
    have H := hSmall x hx.le
    linarith only [H,abs_nonneg (deriv G x)]
  have hA' : Finite.recurrenceLink M.reconstructed m≤A := (hCoupling n m hm hmN).2.1.trans
    (hCoupling n m hm hmN).2.2
  have hP (j : ℕ) (hj : j≤m) :
      ((Finite.normalizedLeading M.reconstructed j).eval y)^2≤(2*U)*(m:ℝ) := by
    let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le (hj.trans hmN)⟩
    have hi : (i.val:ℝ)≤(m:ℝ) := by dsimp only [i]; exact_mod_cast hj
    have H := (hGround n i (hi.trans hDegree)).2.1
    have hC : (i.val:ℝ)+1≤2*(m:ℝ) := by linarith only [hi,hm₁]
    have H' : Finite.normalizedLeading M.reconstructed j=shiftedModelPolynomial hβ n i :=
      Finite.normalizedLeading_eq_orthogonalPolynomial M i
    rw [H']
    exact H.trans ((mul_le_mul_of_nonneg_left hC hU.le).trans_eq (by ring))
  have hV : M.christoffelValue m y≤L/(m:ℝ)^2 := (hValue n m hm
    (hmN.trans (Nat.le_succ _)) hDegree).2
  have H := M.christoffel_taylor_small_cutoff hm hmN y hy hNodes hDₙ hA (by positivity : 0<2*U) hL
    G hG hFirst hSecond hA' (hP m le_rfl) (hP (m-1) (Nat.sub_le _ _)) hV
  have hW (i : Fin (n+1)) : M.weight i=appendixPolynomialWeight hβ i :=
    (cosine_spectral_weights_shifted hβ i).symm
  refine (show _≤(A*Dₙ*(2*U)*(1+A)*L)*Λ/(N*(m:ℝ)) by simpa only [hW] using H).trans_eq ?_
  dsimp only [Dₙ]
  field_simp [hN.ne']
  ring

end
end PersymmetricExtremals
