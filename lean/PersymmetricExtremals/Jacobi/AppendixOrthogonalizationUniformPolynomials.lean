import PersymmetricExtremals.Jacobi.AppendixOrthogonalizationUniformData
import PersymmetricExtremals.Jacobi.AppendixProjectionNormBound
import PersymmetricExtremals.Jacobi.AppendixModelGroundGrowth

namespace PersymmetricExtremals

open Polynomial Real Set PersymmetricExtremals.Finite.CosineModel
noncomputable section

/-- The polynomial and ground-value estimates of A.12 follow after uniform sampling. -/
theorem appendix_uniform_polynomials_from_sampling {β : ℝ} (hβ : -1<β) {A : ℝ}
    (hA : 0<A) (hSample : appendixSamplingBound hβ A) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, ∀ i : Fin (n+1), i.val≤(n+1)/2+1 →
      let p₀ := shiftedModelPolynomial hβ n i
      let p := (appendixTargetMeasure hβ n).orthogonalPolynomial i
      let z₀ := (shiftedNodes hβ n).value
      let z := (articleNodes β hβ (n+1)).value
      let N := (n:ℝ)+1
      (∀ k : Fin (n+1), ∀ x ∈ uIcc (z₀ k) (z k),
        let κ := (appendixPairEdgeIndex k:ℝ)
        let r := sqrt (N*appendixPolynomialWeight hβ k)
        r*(|p₀.eval x|+|p.eval x|)≤C ∧
          r*(|p₀.derivative.eval x|+|p.derivative.eval x|)≤C*N^2/κ) ∧
      c*((i.val:ℝ)+1)≤(p₀.eval (z₀ 0))^2 ∧
      (p₀.eval (z₀ 0))^2≤C*((i.val:ℝ)+1) ∧
      |p.eval (z 0)|≤C*sqrt ((i.val:ℝ)+1) := by
  obtain ⟨d,B,hd,hB,hData⟩ := appendix_uniform_gram_from_sampling hβ hA hSample
  obtain ⟨M,hM,hMass⟩ := appendix_raw_mass_uniform_upper hβ
  obtain ⟨D,hD,hModel⟩ := appendix_polynomial_segment_bounds hβ
  obtain ⟨c,T,hc,hT,hTop⟩ := appendix_model_top_growth hβ
  let K := (sqrt M/sqrt d)*(1+B)
  have hK : 0<K := by dsimp only [K]; positivity
  let C := max ((1+K)*D) (max T (K*T))
  have hC : 0<C := (by positivity : 0<(1+K)*D).trans_le (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro n i hi
  let p₀ := shiftedModelPolynomial hβ n i
  let p := (appendixTargetMeasure hβ n).orthogonalPolynomial i
  let z₀ := (shiftedNodes hβ n).value
  let z := (articleNodes β hβ (n+1)).value
  let N := (n:ℝ)+1
  let σ := appendixGramSigma hβ i
  let s := ∑ j : Fin i.val, |appendixProjectionRow hβ i j|
  let e := appendixEarlierDegree i
  have hS : 0≤s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hσ : d≤σ := (hData n i hi).2.1
  have hs : s≤B := (hData n i hi).2.2.1
  have hN : 0<N := by dsimp only [N]; positivity
  have hI : (i.val:ℝ)≤N/2+1 := by
    have H : 2*i.val≤(n+1)+2 := by omega
    have H' : (2:ℝ)*(i.val:ℝ)≤((n:ℝ)+1)+2 := by exact_mod_cast H
    dsimp only [N]
    linarith only [H']
  have hEarlier (j : Fin i.val) : ((e j).val:ℝ)≤(i.val:ℝ) := by
    change (j.val:ℝ)≤(i.val:ℝ)
    exact_mod_cast j.isLt.le
  have hFac : sqrt (appendixRawMass hβ n)/sqrt σ≤sqrt M/sqrt d := by
    calc
      _ ≤ sqrt M/sqrt σ := div_le_div_of_nonneg_right (sqrt_le_sqrt (hMass n)) (sqrt_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr hd) (sqrt_le_sqrt hσ)
  have hTransfer (F : ℝ[X] →ₗ[ℝ] ℝ) (u : ℝ) (hu : 0≤u)
      (hF : |F p₀|≤u) (hE : ∀ j : Fin i.val, |F (shiftedModelPolynomial hβ n (e j))|≤u) :
      |F p|≤K*u := by
    have h := appendix_projected_functional_bound hβ i F hF hE
    change |F p|≤(sqrt (appendixRawMass hβ n)/sqrt σ)*u*(1+s) at h
    refine h.trans ?_
    have hLeft : (sqrt (appendixRawMass hβ n)/sqrt σ)*u≤(sqrt M/sqrt d)*u :=
      mul_le_mul_of_nonneg_right hFac hu
    calc
      _ ≤ ((sqrt M/sqrt d)*u)*(1+B) :=
        mul_le_mul hLeft (add_le_add_right hs _) (by linarith only [hS]) (by positivity)
      _ = _ := by dsimp only [K]; ring
  refine ⟨?_,(hTop n i hI).1,?_,?_⟩
  · intro k x hx
    let r := sqrt (N*appendixPolynomialWeight hβ k)
    let κ := (appendixPairEdgeIndex k:ℝ)
    have hr : 0≤r := sqrt_nonneg _
    have hκ : 0≤κ := Nat.cast_nonneg _
    let F : ℝ[X] →ₗ[ℝ] ℝ := r • Polynomial.leval x
    let F' : ℝ[X] →ₗ[ℝ] ℝ := r • (Polynomial.leval x).comp Polynomial.derivative
    have hF (q : ℝ[X]) : |F q|=r*|q.eval x| := by
      change |r*q.eval x|=_
      rw [abs_mul,abs_of_nonneg hr]
    have hF' (q : ℝ[X]) : |F' q|=r*|q.derivative.eval x| := by
      change |r*q.derivative.eval x|=_
      rw [abs_mul,abs_of_nonneg hr]
    have hP₀ := (hModel n i hI k x hx).1
    have hP₀' := (hModel n i hI k x hx).2
    have hP : r*|p.eval x|≤K*D := by
      rw [←hF]
      exact hTransfer F D hD.le ((hF p₀).trans_le hP₀) fun j => (hF _).trans_le
        (hModel n (e j) ((hEarlier j).trans hI) k x hx).1
    have hP' : r*|p.derivative.eval x|≤K*(D*N^2/κ) := by
      rw [←hF']
      exact hTransfer F' _ (div_nonneg (mul_nonneg hD.le (sq_nonneg _)) hκ)
        ((hF' p₀).trans_le hP₀') fun j => (hF' _).trans_le (hModel n (e j) ((hEarlier j).trans hI) k x hx).2
    change r*(|p₀.eval x|+|p.eval x|)≤C ∧
      r*(|p₀.derivative.eval x|+|p.derivative.eval x|)≤C*N^2/κ
    rw [mul_add,mul_add]
    constructor
    · exact (add_le_add hP₀ hP).trans ((by ring : D+K*D=(1+K)*D).le.trans (le_max_left _ _))
    · refine (add_le_add hP₀' hP').trans ?_
      calc
        _ = ((1+K)*D)*N^2/κ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hκ
  · exact (hTop n i hI).2.1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · let F := Polynomial.leval (z 0)
    let u := T*sqrt ((i.val:ℝ)+1)
    have hu : 0≤u := by positivity
    have hF : |F p₀|≤u := (hTop n i hI).2.2
    have hEarlierTop (j : Fin i.val) : |F (shiftedModelPolynomial hβ n (e j))|≤u :=
      (hTop n (e j) ((hEarlier j).trans hI)).2.2.trans
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_left (hEarlier j) _)) hT.le)
    change |F p|≤C*sqrt ((i.val:ℝ)+1)
    exact (hTransfer F u hu hF hEarlierTop).trans ((by dsimp only [u]; ring :
      K*u=(K*T)*sqrt ((i.val:ℝ)+1)).le.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (sqrt_nonneg _)))

end
end PersymmetricExtremals
