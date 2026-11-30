import PersymmetricExtremals.Bessel.NegativeAxis
import PersymmetricExtremals.Jacobi.FiniteMoments

/-! The finite Jacobi resolvent sum equals the logarithmic
derivative of the same scaled finite polynomial. Its limit is the
Bessel logarithmic derivative, which is nonnegative and decreasing.
Source: polynomial logarithmic derivatives and the derivative Mehler--Heine limit.
-/
namespace PersymmetricExtremals.Jacobi
noncomputable section
open Polynomial Set Filter Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The finite Stieltjes resolvent sum over the complete scaled spectrum.
-/
def finiteStieltjes (a b : ℝ) (ha : -1<a) (hb : -1<b) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i:Fin n,finiteLambda a b ha hb n i/(1+s*finiteLambda a b ha hb n i)

/-- Every finite Stieltjes sum is nonnegative on the nonnegative parameter axis.
-/
theorem finiteStieltjes_nonneg {a b s : ℝ} (ha : -1<a) (hb : -1<b)
    (n : ℕ) (hs : 0≤s) : 0≤finiteStieltjes a b ha hb n s := by
  unfold finiteStieltjes
  apply Finset.sum_nonneg
  intro i _
  have hn : 0<n := by have hi := i.isLt; omega
  have hLambda : 0≤finiteLambda a b ha hb n i := div_nonneg (by norm_num) ((finiteSigma_properties ha hb hn).1 i).le
  exact div_nonneg hLambda (by nlinarith [mul_nonneg hs hLambda])

/-- The finite Stieltjes sum is decreasing on the nonnegative axis.
-/
theorem finiteStieltjes_antitone {a b : ℝ} (ha : -1<a) (hb : -1<b) (n : ℕ) :
    AntitoneOn (finiteStieltjes a b ha hb n) (Ici (0:ℝ)) := by
  intro s hs t _ hst
  unfold finiteStieltjes
  apply Finset.sum_le_sum
  intro i _
  have hn : 0<n := by have hi := i.isLt; omega
  have hLambda : 0≤finiteLambda a b ha hb n i := div_nonneg (by norm_num) ((finiteSigma_properties ha hb hn).1 i).le
  exact div_le_div_of_nonneg_left hLambda (by nlinarith [mul_nonneg hs hLambda]) (by nlinarith)

/-- The finite Stieltjes sum is the logarithmic derivative of its negative-axis Jacobi function.
-/
theorem finiteStieltjes_log_derivative {a b s : ℝ} (ha : -1<a) (hb : -1<b)
    {n : ℕ} (hn : 0<n) (hs : 0≤s) :
    finiteStieltjes a b ha hb n s=
      (-2*scaledRealSlope a b n (-2*s))/scaledReal a b n (-2*s) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  let u : ℝ := (-2*s)/(4*(n:ℝ)^2)
  have hp : (shiftedPolynomial a b n).eval u≠0 := by
    have h := scaledReal_negative_ge_one ha hb hn hs
    rw [scaledReal_eq_shifted] at h
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one h)
  have hlog := shifted_logarithmic_derivative ha hb n hp
  rw [scaledReal_eq_shifted]
  unfold scaledRealSlope
  change (∑ i:Fin n,finiteLambda a b ha hb n i/(1+s*finiteLambda a b ha hb n i))=
    (-2*((shiftedPolynomial a b n).derivative.eval u/(4*(n:ℝ)^2)))/(shiftedPolynomial a b n).eval u
  rw [show (-2*((shiftedPolynomial a b n).derivative.eval u/(4*(n:ℝ)^2)))/(shiftedPolynomial a b n).eval u=
      (-1/(2*(n:ℝ)^2))*((shiftedPolynomial a b n).derivative.eval u/(shiftedPolynomial a b n).eval u) by ring,
    hlog,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let r := shiftedRoots a b ha hb n i
  have hr : 0<r := (shiftedRoots_properties ha hb i).2.1
  have hLambda : finiteLambda a b ha hb n i=1/(2*(n:ℝ)^2*r) := by rw [finiteLambda_shifted ha hb i]; ring
  have hd : 0<2*(n:ℝ)^2*r+s := by nlinarith [sq_pos_of_ne_zero hnR]
  have hden : u-shiftedRoots a b ha hb n i= -(2*(n:ℝ)^2*r+s)/(2*(n:ℝ)^2) := by
    dsimp only [u,r]
    field_simp [hnR]
    ring
  rw [hLambda,hden]
  field_simp [hnR,hr.ne',hd.ne']

/-- The finite Stieltjes sums converge to the Bessel logarithmic derivative at every nonnegative parameter.
-/
theorem finiteStieltjes_tendsto {a b s : ℝ} (ha : -1<a) (hb : -1<b) (hs : 0≤s) :
    Tendsto (fun n : ℕ => finiteStieltjes a b ha hb n s) atTop (𝓝 (PersymmetricExtremals.Bessel.stieltjes a s)) := by
  have h := ((scaledRealSlope_tendsto (b := b) ha (-2*s)).const_mul (-2)).div
    (scaledReal_tendsto (b := b) ha (-2*s))
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (PersymmetricExtremals.Bessel.negativeValue_ge_one ha hs)))
  apply (tendsto_congr' ?_).mpr h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact finiteStieltjes_log_derivative ha hb hn hs

end
end PersymmetricExtremals.Jacobi

namespace PersymmetricExtremals.Bessel
noncomputable section
open Set Filter
open scoped Topology

/-- The Bessel Stieltjes function is nonnegative on the entire nonnegative axis.
-/
theorem stieltjes_nonneg {a s : ℝ} (ha : -1<a) (hs : 0≤s) : 0≤stieltjes a s := by
  have hb : (-1:ℝ)<0 := by norm_num
  exact ge_of_tendsto (PersymmetricExtremals.Jacobi.finiteStieltjes_tendsto ha hb hs)
    (Eventually.of_forall (fun n => PersymmetricExtremals.Jacobi.finiteStieltjes_nonneg ha hb n hs))

/-- The Bessel Stieltjes function decreases on the nonnegative axis.
-/
theorem stieltjes_antitone {a : ℝ} (ha : -1<a) : AntitoneOn (stieltjes a) (Ici (0:ℝ)) := by
  intro s hs t ht hst
  have hb : (-1:ℝ)<0 := by norm_num
  exact le_of_tendsto_of_tendsto (PersymmetricExtremals.Jacobi.finiteStieltjes_tendsto ha hb ht)
    (PersymmetricExtremals.Jacobi.finiteStieltjes_tendsto ha hb hs)
    (Eventually.of_forall (fun n => PersymmetricExtremals.Jacobi.finiteStieltjes_antitone ha hb n hs ht hst))

end
end PersymmetricExtremals.Bessel
