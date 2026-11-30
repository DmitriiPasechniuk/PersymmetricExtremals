import PersymmetricExtremals.Finite.AffineOrthogonalPolynomial
import PersymmetricExtremals.Finite.CosineModelWeightData
import PersymmetricExtremals.Finite.CosineVolterra
import Mathlib.MeasureTheory.Measure.Dirac.Basic

namespace PersymmetricExtremals.Finite.CosineModel

open Polynomial Chains MeasureTheory
noncomputable section

variable {β : ℝ} {n : ℕ}

/-- The first-site finite spectral measure of the shifted model. -/
def shiftedModelMeasure (hβ : -1 < β) (n : ℕ) : DiscreteMeasure (n+1) :=
  (shiftedNodes hβ n).measure (spectralWeights (shiftedNodes hβ n) (shiftedModelFiber hβ n))

/-- The orthonormal polynomial of the shifted-chain spectrum. -/
def shiftedModelPolynomial (hβ : -1 < β) (n : ℕ) (i : Fin (n+1)) : ℝ[X] :=
  (shiftedModelMeasure hβ n).orthogonalPolynomial i

/-- The Borel measure represented by the finite first-site spectrum. -/
def shiftedModelBorelMeasure (hβ : -1 < β) (n : ℕ) : Measure ℝ :=
  ∑ k : Fin (n+1), ENNReal.ofReal ((shiftedModelMeasure hβ n).weight k) •
    Measure.dirac ((shiftedModelMeasure hβ n).node k)

theorem shiftedModelBorelMeasure_eq (hβ : -1 < β) (n : ℕ) :
    shiftedModelBorelMeasure hβ n =
      ∑ k : Fin (n+1),
        ENNReal.ofReal ((spectralWeights (betaModelNodes hβ n) (betaModelFiber hβ n)).val k) •
          Measure.dirac ((shiftedNodes hβ n).value k) := by
  unfold shiftedModelBorelMeasure
  apply Finset.sum_congr rfl
  intro i _
  change ENNReal.ofReal ((spectralWeights (shiftedNodes hβ n) (shiftedModelFiber hβ n)).val i) •
    Measure.dirac ((shiftedNodes hβ n).value i)=_
  rw [← cosine_spectral_weights_shifted hβ i]

private theorem shiftedModelPoly_eq_normalized (hβ : -1 < β) (i : Fin (n+1)) :
    shiftedModelPolynomial hβ n i=normalizedLeading (shiftedModel hβ n) i := by
  let M := shiftedModelMeasure hβ n
  let S := shiftedNodes hβ n
  let J := shiftedModelFiber hβ n
  have hrec : M.reconstructed=shiftedModel hβ n :=
    congrArg Subtype.val (reconstruct_spectralWeights S J)
  have h := normalizedLeading_eq_orthogonalPolynomial M i
  rw [hrec] at h
  exact h.symm

theorem shiftedModelPolynomial_eval (hβ : -1 < β) (i : Fin (n+1)) (x : ℝ) :
    (shiftedModelPolynomial hβ n i).eval x =
      (modelPolynomial n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ) i).eval
        ((x-epsilon β n)/(1-epsilon β n)) := by
  let d := betaRight β
  have hd : 0<d := betaRight_pos hβ
  have hhalf : (0:ℝ)<1/2 := by norm_num
  have hJ : (betaModel hβ n).Irreducible := model_irreducible hhalf hd
  have hC := sub_pos.mpr (epsilon_lt_one (n := n) hβ)
  rw [shiftedModelPoly_eq_normalized hβ i]
  have h := normalizedLeading_eval_affine (betaModel hβ n) hJ hC (epsilon β n) x
    (Nat.le_of_lt_succ i.isLt)
  change (normalizedLeading (shiftedModel hβ n) i).eval x =
    (modelPolynomial n (1/2) d hhalf hd i).eval ((x-epsilon β n)/(1-epsilon β n))
  change
    (normalizedLeading (shiftedModel hβ n) i).eval x =
      (normalizedLeading (betaModel hβ n) i).eval ((x-epsilon β n)/(1-epsilon β n)) at h
  rw [h]
  let y := (x-epsilon β n)/(1-epsilon β n)
  have hv := complexModelValue_eq_polynomial hhalf hd i ((algebraMap ℝ ℂ) y)
  unfold complexModelValue at hv
  rw [Polynomial.eval₂_hom,Polynomial.eval₂_hom] at hv
  exact (algebraMap ℝ ℂ).injective hv

theorem shiftedModelPolynomial_derivative_eval (hβ : -1 < β) (i : Fin (n+1)) (x : ℝ) :
    (shiftedModelPolynomial hβ n i).derivative.eval x =
      (modelPolynomial n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ) i).derivative.eval
        ((x-epsilon β n)/(1-epsilon β n))/(1-epsilon β n) := by
  let P := modelPolynomial n (1/2) (betaRight β) (by norm_num) (betaRight_pos hβ) i
  let Q := shiftedModelPolynomial hβ n i
  let c := 1-epsilon β n
  let e := epsilon β n
  let f (y : ℝ) := (y-e)/c
  have hf : HasDerivAt f (1/c) x := (((hasDerivAt_id x).sub_const e).div_const c)
  have hP := (P.hasDerivAt (f x)).comp x hf
  have hEq : (fun y => Q.eval y)=fun y => P.eval (f y) := funext (shiftedModelPolynomial_eval hβ i)
  have hQ := Q.hasDerivAt x
  rw [hEq] at hQ
  have H := hQ.unique hP
  change Q.derivative.eval x=P.derivative.eval (f x)/c
  rw [H]
  simp only [div_eq_mul_inv,one_mul]

end
end PersymmetricExtremals.Finite.CosineModel
