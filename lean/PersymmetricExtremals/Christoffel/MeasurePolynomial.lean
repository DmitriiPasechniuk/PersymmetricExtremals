import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic

namespace PersymmetricExtremals.Christoffel

open Polynomial Set MeasureTheory Filter
noncomputable section

/-- A finite initial segment of the orthonormal polynomials of a given measure. -/
structure PolynomialFamily (μ : Measure ℝ) (N : ℕ) where
  polynomial : Fin N → ℝ[X]
  degree (j : Fin N) : (polynomial j).natDegree=j.val
  leading_pos (j : Fin N) : 0<(polynomial j).leadingCoeff
  orthogonal (i j : Fin N) :
    (∫ x, (polynomial i).eval x*(polynomial j).eval x ∂μ)=if i=j then 1 else 0

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ}
variable (hμ : ∀ᵐ x ∂μ, x∈Icc L 1)

include hμ in
theorem integrable_continuous_on_support {f : ℝ → ℝ} (hf : ContinuousOn f (Icc L 1)) :
    Integrable f μ := by
  have h : Integrable f (μ.restrict (Icc L 1)) := hf.integrableOn_compact isCompact_Icc
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h

include hμ in
theorem integrable_polynomial (p : ℝ[X]) : Integrable (fun x => p.eval x) μ :=
  integrable_continuous_on_support hμ p.continuous.continuousOn

/-- Integration of a polynomial for an arbitrary compactly supported probability measure. -/
def polynomialIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂μ
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (integrable_polynomial hμ p) (integrable_polynomial hμ q)
  map_smul' a p := by simp only [eval_smul,smul_eq_mul]; exact integral_const_mul a _

def pairingLinear (p : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ :=
  (polynomialIntegral hμ).comp (LinearMap.mulLeft ℝ p)

/-- The exact product integral of two real polynomials. -/
def pairing (p q : ℝ[X]) : ℝ := pairingLinear hμ p q

theorem pairing_eq_integral (p q : ℝ[X]) :
    pairing hμ p q=∫ x, p.eval x*q.eval x ∂μ := by
  change (∫ x, (p*q).eval x ∂μ)=_
  simp only [eval_mul]

theorem pairing_comm (p q : ℝ[X]) : pairing hμ p q=pairing hμ q p := by
  change polynomialIntegral hμ (p*q)=polynomialIntegral hμ (q*p)
  rw [mul_comm]

theorem pairing_self_nonneg (p : ℝ[X]) : 0≤pairing hμ p p := by
  rw [pairing_eq_integral]
  exact integral_nonneg (fun _ => mul_self_nonneg _)

theorem pairing_add_right (p q r : ℝ[X]) :
    pairing hμ p (q+r)=pairing hμ p q+pairing hμ p r := (pairingLinear hμ p).map_add q r

theorem pairing_mul_C_right (p q : ℝ[X]) (a : ℝ) :
    pairing hμ p (a • q)=a*pairing hμ p q := (pairingLinear hμ p).map_smul a q

theorem pairing_sub_right (p q r : ℝ[X]) :
    pairing hμ p (q-r)=pairing hμ p q-pairing hμ p r := (pairingLinear hμ p).map_sub q r

theorem pairing_add_left (p q r : ℝ[X]) :
    pairing hμ (p+q) r=pairing hμ p r+pairing hμ q r := by
  rw [pairing_comm hμ (p+q),pairing_add_right]
  rw [pairing_comm hμ r p,pairing_comm hμ r q]

theorem pairing_sub_left (p q r : ℝ[X]) :
    pairing hμ (p-q) r=pairing hμ p r-pairing hμ q r := by
  rw [pairing_comm hμ (p-q),pairing_sub_right]
  rw [pairing_comm hμ r p,pairing_comm hμ r q]

theorem pairing_mul_C_left (p q : ℝ[X]) (a : ℝ) :
    pairing hμ (a • p) q=a*pairing hμ p q := by
  rw [pairing_comm hμ (a • p),pairing_mul_C_right,pairing_comm hμ q p]

theorem pairing_mul_self_add {p q : ℝ[X]} (h : pairing hμ p q=0) :
    pairing hμ (p+q) (p+q)=pairing hμ p p+pairing hμ q q := by
  rw [pairing_add_left,pairing_add_right,pairing_add_right,h,pairing_comm hμ q p,h,add_zero,zero_add]

namespace PolynomialFamily

variable {N : ℕ} (P : PolynomialFamily μ N)

theorem pairing_eq_ite (i j : Fin N) :
    pairing hμ (P.polynomial i) (P.polynomial j)=if i=j then 1 else 0 :=
  (pairing_eq_integral hμ _ _).trans (P.orthogonal i j)

/-- Extending by monomials lets the degree-graded span theorem apply to the supplied family. -/
private def sequence : Polynomial.Sequence ℝ :=
  ⟨fun j => if h : j<N then P.polynomial ⟨j,h⟩ else X^j,fun j => by
    split_ifs with hj
    · rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (P.leading_pos ⟨j,hj⟩).ne'),P.degree]
    · exact degree_X_pow j⟩

omit [IsProbabilityMeasure μ] in
private theorem sequence_eq (j : Fin N) : P.sequence j.val=P.polynomial j :=
  dite_eq_left j.isLt

omit [IsProbabilityMeasure μ] in
private theorem degree_span_eq (m : ℕ) (hm : m≤N) :
    Submodule.span ℝ (P.sequence '' Iio m)=degreeLT ℝ m := by
  apply P.sequence.span_degreeLT
  intro j hj
  let i : Fin N := ⟨j,hj.trans_le hm⟩
  have H : P.sequence j=P.polynomial i := P.sequence_eq i
  rw [H]
  exact isUnit_iff_ne_zero.mpr (P.leading_pos i).ne'

theorem orthogonal_lower (j : Fin N) (q : ℝ[X]) (hq : q.natDegree<j.val) :
    pairing hμ (P.polynomial j) q=0 := by
  let A := pairingLinear hμ (P.polynomial j)
  have hSpan : q∈Submodule.span ℝ (P.sequence '' Iio j.val) := by
    rw [P.degree_span_eq j.val j.isLt.le,mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hq)
  have hKer : Submodule.span ℝ (P.sequence '' Iio j.val)≤LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let k : Fin N := ⟨i,(show i<j.val from hi).trans j.isLt⟩
    have he : P.sequence i=P.polynomial k := P.sequence_eq k
    change P.sequence i∈LinearMap.ker A
    rw [he]
    apply LinearMap.mem_ker.mpr
    change pairing hμ (P.polynomial j) (P.polynomial k)=0
    have hne : j≠k := Fin.ne_of_gt (show k<j from hi)
    rw [P.pairing_eq_ite hμ,ite_eq_right hne]
  exact hKer hSpan

theorem expansion (q : ℝ[X]) (hq : q.natDegree<N) :
    q=∑ i : Fin N, pairing hμ (P.polynomial i) q • P.polynomial i := by
  let T : ℝ[X] →ₗ[ℝ] ℝ[X] :=
    ∑ i : Fin N, (pairingLinear hμ (P.polynomial i)).smulRight (P.polynomial i)
  have hT (v : ℝ[X]) : T v=∑ i : Fin N, pairing hμ (P.polynomial i) v • P.polynomial i := by
    simp only [T,LinearMap.sum_apply,LinearMap.smulRight_apply,pairing]
  let D := T-LinearMap.id
  have hQ : q∈Submodule.span ℝ (P.sequence '' Iio N) := by
    rw [P.degree_span_eq N le_rfl,mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hq)
  have hK : Submodule.span ℝ (P.sequence '' Iio N)≤LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    let k : Fin N := ⟨j,hj⟩
    have h : P.sequence j=P.polynomial k := P.sequence_eq k
    change P.sequence j∈LinearMap.ker D
    rw [h]
    apply LinearMap.mem_ker.mpr
    change T (P.polynomial k)-P.polynomial k=0
    rw [hT]
    simp only [P.pairing_eq_ite hμ]
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl,one_smul,sub_self]
    · exact fun j _ hj => by rw [ite_eq_right hj,zero_smul]
    · simp
  have H : T q-q=0 := hK hQ
  exact (sub_eq_zero.mp H).symm.trans (hT q)

theorem polynomial_zero_eq_one (i : Fin N) (hi : i.val=0) :
    P.polynomial i=1 := by
  let p := P.polynomial i
  let a := p.leadingCoeff
  have hD : p.natDegree=0 := (P.degree i).trans hi
  have hP : p=C a := by
    have H : a=p.coeff 0 := by dsimp only [a]; rw [leadingCoeff,hD]
    rw [H]
    exact eq_C_of_natDegree_eq_zero hD
  have ha : 0<a := P.leading_pos i
  have hNorm : a*a=1 := by
    have h := P.orthogonal i i
    change (∫ x, p.eval x*p.eval x ∂μ)=(if i=i then 1 else 0) at h
    simpa [hP] using h
  have hA : a=1 := by nlinarith only [ha,hNorm,sq_nonneg (a-1)]
  rw [show P.polynomial i=p from rfl,hP,hA,C_1]

end PolynomialFamily
end
end PersymmetricExtremals.Christoffel
