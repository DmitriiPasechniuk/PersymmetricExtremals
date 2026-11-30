import PersymmetricExtremals.Bessel.Enumeration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The classical positive-axis Bessel function is defined by its
normalized entire series. The complete increasing zero list gives
j_(alpha,k), sigma_k and Lambda_k, with positivity, order and endpoint limits.
Source: DLMF 10.2.2, the defining Bessel series with its Gamma normalization.
-/
namespace PersymmetricExtremals.Bessel
noncomputable section
open Real Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The classical real Bessel function on the positive axis, realized by its normalized entire series.
-/
def cylindrical (a x : ℝ) : ℝ := (x/2)^a/Real.Gamma (a+1)*realNormalized a (x^2)

/-- The positive Bessel zeros, indexed from zero instead of the one.
-/
def positiveZero (a : ℝ) (ha : -1<a) (n : ℕ) : ℝ := √(sigma a ha n)

/-- The Bessel edge eigenvalue sequence.
-/
def edgeValue (a : ℝ) (ha : -1<a) (n : ℕ) : ℝ := 2/sigma a ha n

/-- On the positive axis the zeros of the classical Bessel function are the zeros of the
normalized entire function.
-/
theorem cylindrical_zero_iff {a x : ℝ} (ha : -1<a) (hx : 0<x) :
    cylindrical a x=0 ↔ normalized (a:ℂ) ((x^2:ℝ):ℂ)=0 := by
  have hG : 0<Real.Gamma (a+1) := Real.Gamma_pos_of_pos (by linarith)
  rw [cylindrical,mul_eq_zero,or_iff_right (ne_of_gt (div_pos
    (Real.rpow_pos_of_pos (by positivity : 0<x/2) _) hG)),realNormalized_zero_iff]

/-- Every constructed positive Bessel zero is strictly positive and its square is the enumerated spectral zero.
-/
theorem positiveZero_properties {a : ℝ} (ha : -1<a) (n : ℕ) :
    0<positiveZero a ha n ∧ (positiveZero a ha n)^2=sigma a ha n := by
  have hp := spectralZero_pos ha (sigma_mem ha n)
  exact ⟨Real.sqrt_pos.mpr hp,Real.sq_sqrt hp.le⟩

/-- Every constructed j is a positive zero of the classical Bessel function.
-/
theorem positiveZero_is_zero {a : ℝ} (ha : -1<a) (n : ℕ) :
    cylindrical a (positiveZero a ha n)=0 := by
  rw [cylindrical_zero_iff ha (positiveZero_properties ha n).1,(positiveZero_properties ha n).2]
  exact sigma_mem ha n

/-- The positive Bessel zeros are strictly increasing.
-/
theorem positiveZero_strictMono {a : ℝ} (ha : -1<a) : StrictMono (positiveZero a ha) := by
  intro m n hmn
  exact Real.sqrt_lt_sqrt (spectralZero_pos ha (sigma_mem ha m)).le (sigma_strictMono ha hmn)

/-- Every positive zero of the classical Bessel function occurs in the constructed sequence.
-/
theorem positiveZero_exhaustive {a x : ℝ} (ha : -1<a) (hx : 0<x)
    (hz : cylindrical a x=0) : ∃ n,positiveZero a ha n=x := by
  obtain ⟨n,hn⟩ := sigma_exhaustive ha ((cylindrical_zero_iff ha hx).mp hz)
  refine ⟨n,?_⟩
  rw [positiveZero,hn,Real.sqrt_sq hx.le]

/-- Every Bessel edge value is positive, and the sequence strictly decreases.
-/
theorem edgeValue_properties {a : ℝ} (ha : -1<a) :
    (∀ n,0<edgeValue a ha n) ∧ StrictAnti (edgeValue a ha) := by
  refine ⟨fun n => div_pos (by norm_num) (spectralZero_pos ha (sigma_mem ha n)),?_⟩
  intro m n hmn
  exact div_lt_div_of_pos_left (by norm_num) (spectralZero_pos ha (sigma_mem ha m)) (sigma_strictMono ha hmn)

end
end PersymmetricExtremals.Bessel
