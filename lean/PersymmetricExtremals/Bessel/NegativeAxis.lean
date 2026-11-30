import PersymmetricExtremals.Jacobi.FiniteProduct
import PersymmetricExtremals.Jacobi.FiniteMoments
import PersymmetricExtremals.Jacobi.ScaledDerivatives

/-! The normalized Bessel function is evaluated on the negative
spectral axis. Its value is at least one, its derivatives obey
the modified equation, and its logarithmic derivative satisfies
the Riccati identity used to rule out escaped finite trace.
Source: the Bessel equation and the finite positive Jacobi products.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Set Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The finite Jacobi polynomial on the negative spectral axis is its positive resolvent product.
-/
theorem negative_scaled_product {a b : ℝ} (ha : -1<a) (hb : -1<b)
    {n : ℕ} (hn : 0<n) (s : ℝ) :
    scaledReal a b n (-2*s)=∏ i:Fin n,(1+s*finiteLambda a b ha hb n i) := by
  rw [scaledReal_eq_shifted,shiftedPolynomial_product ha hb n]
  apply Finset.prod_congr rfl
  intro i _
  rw [finiteLambda_shifted ha hb i]
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hnR,(shiftedRoots_properties ha hb i).2.1.ne']
  ring

/-- The negative-axis finite Jacobi function is at least one for every nonnegative resolvent parameter.
-/
theorem scaledReal_negative_ge_one {a b s : ℝ} (ha : -1<a) (hb : -1<b)
    {n : ℕ} (hn : 0<n) (hs : 0≤s) : 1≤scaledReal a b n (-2*s) := by
  rw [negative_scaled_product ha hb hn]
  apply Finset.one_le_prod₀
  intro i _
  have hLambda : 0≤finiteLambda a b ha hb n i :=
    div_nonneg (by norm_num) ((finiteSigma_properties ha hb hn).1 i).le
  linarith [mul_nonneg hs hLambda]

end
end PersymmetricExtremals.Jacobi

namespace PersymmetricExtremals.Bessel
noncomputable section
open Set Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The normalized Bessel function on the negative spectral axis at the resolvent scale.
-/
def negativeValue (a s : ℝ) : ℝ := realNormalized a (-2*s)

/-- The ordinary first derivative of the negative-axis Bessel value.
-/
def negativeSlope (a s : ℝ) : ℝ := -2*realSlope a (-2*s)

/-- The ordinary second derivative of the negative-axis Bessel value.
-/
def negativeAcceleration (a s : ℝ) : ℝ := 4*realAcceleration a (-2*s)

/-- The negative-axis Bessel value is at least one for all s>=0.
-/
theorem negativeValue_ge_one {a s : ℝ} (ha : -1<a) (hs : 0≤s) : 1≤negativeValue a s := by
  have hb : (-1:ℝ)<0 := by norm_num
  apply ge_of_tendsto (PersymmetricExtremals.Jacobi.scaledReal_tendsto (b := 0) ha (-2*s))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact PersymmetricExtremals.Jacobi.scaledReal_negative_ge_one ha hb hn hs

/-- The negative-axis slope is the first ordinary derivative everywhere.
-/
theorem negativeValue_hasDerivAt (a s : ℝ) : HasDerivAt (negativeValue a) (negativeSlope a s) s := by
  have h := (realNormalized_hasDerivAt a (-2*s)).comp s ((hasDerivAt_id s).const_mul (-2))
  convert h using 1
  · rfl
  · dsimp only [negativeSlope,id_eq]
    ring

/-- The negative-axis acceleration is the derivative of its first slope everywhere.
-/
theorem negativeSlope_hasDerivAt (a s : ℝ) : HasDerivAt (negativeSlope a) (negativeAcceleration a s) s := by
  have h := ((realSlope_hasDerivAt a (-2*s)).comp s ((hasDerivAt_id s).const_mul (-2))).const_mul (-2)
  convert h using 1
  · rfl
  · dsimp only [negativeAcceleration,id_eq]
    ring

/-- The negative-axis Bessel function satisfies the modified differential equation.
-/
theorem negative_equation {a : ℝ} (ha : -1<a) (s : ℝ) :
    2*s*negativeAcceleration a s+2*(a+1)*negativeSlope a s-negativeValue a s=0 := by
  unfold negativeAcceleration negativeSlope negativeValue
  linear_combination -(realNormalized_equation ha (-2*s))

/-- The negative-axis Bessel function has value one at zero.
-/
theorem negativeValue_zero {a : ℝ} (ha : -1<a) : negativeValue a 0=1 := by
  simp only [negativeValue,realNormalized,mul_zero,Complex.ofReal_zero,
    normalized_zero (a := (a:ℂ)) (by simpa using ha),Complex.one_re]

/-- The first negative-axis Bessel derivative at zero is the edge mass expression.
-/
theorem negativeSlope_zero {a : ℝ} (ha : -1<a) : negativeSlope a 0=1/(2*(a+1)) := by
  unfold negativeSlope realSlope
  simp only [mul_zero,Complex.ofReal_zero]
  rw [(normalized_hasDerivAt_zero (a := (a:ℂ)) (by simpa using ha)).deriv]
  have he : (-1:ℂ)/(4*((a:ℂ)+1))=((-1/(4*(a+1)):ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.ofReal_re]
  field_simp [show a+1≠0 by linarith]
  ring

/-- The negative-axis Bessel logarithmic derivative.
-/
def stieltjes (a s : ℝ) : ℝ := negativeSlope a s/negativeValue a s

/-- The ordinary slope of the Bessel logarithmic derivative.
-/
def stieltjesSlope (a s : ℝ) : ℝ :=
  (negativeAcceleration a s*negativeValue a s-(negativeSlope a s)^2)/(negativeValue a s)^2

/-- The declared Bessel Stieltjes slope is its ordinary derivative on s>=0.
-/
theorem stieltjes_hasDerivAt {a s : ℝ} (ha : -1<a) (hs : 0≤s) :
    HasDerivAt (stieltjes a) (stieltjesSlope a s) s := by
  have h := (negativeSlope_hasDerivAt a s).div (negativeValue_hasDerivAt a s)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (negativeValue_ge_one ha hs)))
  rw [show stieltjes a=negativeSlope a/negativeValue a by rfl]
  simpa only [stieltjesSlope,pow_two] using h

/-- The Bessel Stieltjes transform has its exact central mass normalization.
-/
theorem stieltjes_zero {a : ℝ} (ha : -1<a) : stieltjes a 0=1/(2*(a+1)) := by
  rw [stieltjes,negativeValue_zero ha,negativeSlope_zero ha,div_one]

/-- The Bessel Stieltjes transform satisfies its exact Riccati identity on the nonnegative axis.
-/
theorem stieltjes_equation {a s : ℝ} (ha : -1<a) (hs : 0≤s) :
    2*s*(stieltjesSlope a s+(stieltjes a s)^2)+2*(a+1)*stieltjes a s-1=0 := by
  have hf : negativeValue a s≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (negativeValue_ge_one ha hs))
  unfold stieltjesSlope stieltjes
  field_simp [hf]
  linear_combination negativeValue a s*(negative_equation ha s)

end
end PersymmetricExtremals.Bessel
