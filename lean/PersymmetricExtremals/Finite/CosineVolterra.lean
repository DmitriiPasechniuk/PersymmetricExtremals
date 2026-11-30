import PersymmetricExtremals.Finite.CosineReflection
import PersymmetricExtremals.Finite.NormalizedPolynomialRecurrence
import PersymmetricExtremals.Finite.VolterraRecurrence
import Mathlib.Basic.Complex.Basic

namespace PersymmetricExtremals.Finite.CosineModel

open Polynomial Chains
noncomputable section

variable {n : ℕ} {γ d : ℝ}

/-- The recurrence-index form of the cosine-chain spectral polynomials. -/
def complexModelValue (n : ℕ) (hγ : 0 < γ) (hd : 0 < d) (m : ℕ) (z : ℂ) : ℂ :=
  (normalizedLeading (model n γ d hγ hd) m).eval₂ (algebraMap ℝ ℂ) z

private theorem normalizedLeading_eq_modelPolynomial (hγ : 0 < γ) (hd : 0 < d)
    (i : Fin (n+1)) :
    normalizedLeading (model n γ d hγ hd) i = modelPolynomial n γ d hγ hd i := by
  let J := model n γ d hγ hd
  let hJ : J.Irreducible := model_irreducible hγ hd
  let S := orderedJacobiNodes J hJ
  let L : Fiber (n+1) S.polynomial := ⟨J,hJ,orderedJacobiNodes_charpoly J hJ⟩
  let M := groundStateMeasure J hJ
  have h : M.reconstructed = J :=
    congrArg Subtype.val (reconstruct_spectralWeights S L)
  have hp := normalizedLeading_eq_orthogonalPolynomial M i
  rw [h] at hp
  exact hp

theorem complexModelValue_eq_polynomial (hγ : 0 < γ) (hd : 0 < d)
    (i : Fin (n+1)) (z : ℂ) :
    complexModelValue n hγ hd i z = (modelPolynomial n γ d hγ hd i).eval₂ (algebraMap ℝ ℂ) z := by
  unfold complexModelValue
  rw [normalizedLeading_eq_modelPolynomial hγ hd i]

theorem modelPolynomial_top_eval (hγ : 0 < γ) (hd : 0 < d) (i : Fin (n+1)) :
    (modelPolynomial n γ d hγ hd i).eval (topNode n γ d) = ground n γ d hγ hd i := by
  rw [← model_topEigenvalue (n := n) hγ hd]
  exact (groundState_polynomial_evaluation (model n γ d hγ hd) (model_irreducible hγ hd) i).symm

theorem complexModelValue_top (hγ : 0 < γ) (hd : 0 < d) (i : Fin (n+1)) :
    complexModelValue n hγ hd i (topNode n γ d : ℂ) = (ground n γ d hγ hd i : ℂ) := by
  rw [complexModelValue_eq_polynomial hγ hd i]
  change (modelPolynomial n γ d hγ hd i).eval₂ (algebraMap ℝ ℂ)
    ((algebraMap ℝ ℂ) (topNode n γ d)) = _
  rw [Polynomial.eval₂_hom,modelPolynomial_top_eval hγ hd i]
  rfl

theorem model_wronskian (hγ : 0 < γ) (hd : 0 < d) (z : ℂ) :
    let J := model n γ d hγ hd
    let top : ℂ := topNode n γ d
    let p (m : ℕ) := complexModelValue n hγ hd m z
    let u (m : ℕ) := complexModelValue n hγ hd m top
    let W (m : ℕ) := discreteWronskian (fun k => (recurrenceLink J k : ℂ)) p u m
    (∀ m : ℕ, m+1<n → W (m+1)-W m=(z-top)*u (m+1)*p (m+1)) ∧
    (∀ m : ℕ, m<n → W m=(z-top)*(∑ j ∈ Finset.range (m+1),u j*p j)) := by
  dsimp only
  let J := model n γ d hγ hd
  let hJ : J.Irreducible := model_irreducible hγ hd
  let top : ℂ := topNode n γ d
  let a (m : ℕ) : ℂ := recurrenceLink J m
  let b (m : ℕ) : ℂ := J.data.b m
  let p (m : ℕ) := complexModelValue n hγ hd m z
  let u (m : ℕ) := complexModelValue n hγ hd m top
  exact wronskian_of_three_term a b p u z top n (by simp [a])
    (fun _ hm => normalizedLeading_recurrence_eval J hJ (algebraMap ℝ ℂ) z hm)
    (fun _ hm => normalizedLeading_recurrence_eval J hJ (algebraMap ℝ ℂ) top hm)

theorem model_volterra (hγ : 0 < γ) (hd : 0 < d) (z : ℂ) :
    let J := model n γ d hγ hd
    let top : ℂ := topNode n γ d
    let p (m : ℕ) := complexModelValue n hγ hd m z
    let u (m : ℕ) := complexModelValue n hγ hd m top
    ∀ m : ℕ, m ≤ n → p m/u m =
      1+(z-top)*∑ l ∈ Finset.range m,
        ((∑ j ∈ Finset.range (l+1),u j*p j)/((recurrenceLink J (l+1):ℂ)*u l*u (l+1))) := by
  dsimp only
  let J := model n γ d hγ hd
  let hJ : J.Irreducible := model_irreducible hγ hd
  let top : ℂ := topNode n γ d
  let a (m : ℕ) : ℂ := recurrenceLink J m
  let b (m : ℕ) : ℂ := J.data.b m
  let p (m : ℕ) := complexModelValue n hγ hd m z
  let u (m : ℕ) := complexModelValue n hγ hd m top
  have ha₀ : a 0=0 := by simp [a]
  have hu₀ : u 0=1 := by simp [u,complexModelValue]
  have hp₀ : p 0=1 := by simp [p,complexModelValue]
  have ha (m : ℕ) (hm : m<n) : a (m+1) ≠ 0 := by
    change (recurrenceLink J (m+1):ℂ) ≠ 0
    have H := (recurrenceLink_pos hJ hm).ne'
    exact_mod_cast H
  have hu (m : ℕ) (hm : m≤n) : u m ≠ 0 := by
    let i : Fin (n+1) := ⟨m,Nat.lt_succ_of_le hm⟩
    change complexModelValue n hγ hd i (topNode n γ d : ℂ) ≠ 0
    rw [complexModelValue_top hγ hd i]
    have H := (groundState_pos J hJ i).ne'
    exact_mod_cast H
  have hp (m : ℕ) (hm : m<n) :
      a (m+1)*p (m+1)+b m*p m+a m*p (m-1)=z*p m :=
    normalizedLeading_recurrence_eval J hJ (algebraMap ℝ ℂ) z hm
  have hground (m : ℕ) (hm : m<n) :
      a (m+1)*u (m+1)+b m*u m+a m*u (m-1)=top*u m :=
    normalizedLeading_recurrence_eval J hJ (algebraMap ℝ ℂ) top hm
  exact volterra_of_three_term a b p u z top n ha₀ hu₀ hp₀ ha hu hp hground

end
end PersymmetricExtremals.Finite.CosineModel
