import PersymmetricExtremals.Chains.SineContinuum.ThetaLimits
import PersymmetricExtremals.Operators.SineJacobi.EllipticLanden

/-! The theta modulus `θ₂²/θ₃²`, its Landen transformation, and `K = (π/2) θ₃²`.
Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/--
The theta modulus `θ₂² / θ₃²`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
def thetaModulus (v : ℝ) : ℝ := thetaTwo v^2/thetaThree v^2

/--
The bound `0 < thetaModulus v`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_positive {v : ℝ} (hv : 0 < v) : 0 < thetaModulus v :=
  div_pos (sq_pos_of_pos (gaussianTheta_positive _ hv))
    (sq_pos_of_pos (gaussianTheta_positive _ hv))

/--
The bound `thetaModulus v < 1`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_lt_one {v : ℝ} (hv : 0 < v) : thetaModulus v < 1 := by
  have h₃ : 0 < thetaThree v := gaussianTheta_positive _ hv
  have h₂ : 0 < thetaTwo v := gaussianTheta_positive _ hv
  have h₄ := thetaFour_positive hv
  have he := theta_quartic hv
  have hlt : thetaTwo v^2 < thetaThree v^2 := by
    nlinarith [sq_nonneg (thetaTwo v^2-thetaThree v^2),pow_pos h₄ 4]
  exact (div_lt_one (sq_pos_of_pos h₃)).mpr hlt

/--
The identity `sqrt (thetaModulus v) = thetaTwo v/thetaThree v`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_sqrt {v : ℝ} (hv : 0 < v) :
    sqrt (thetaModulus v) = thetaTwo v/thetaThree v := by
  rw [thetaModulus,← div_pow,sqrt_sq]
  exact (div_pos (gaussianTheta_positive _ hv) (gaussianTheta_positive _ hv)).le

/--
The theta modulus satisfies the Landen transformation.

The identity `thetaModulus v = 2*sqrt (thetaModulus (2*v))/(1+thetaModulus (2*v))`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_landen {v : ℝ} (hv : 0 < v) :
    thetaModulus v = 2*sqrt (thetaModulus (2*v))/(1+thetaModulus (2*v)) := by
  -- Clear the denominators using the available nonzero hypotheses, then verify the remaining
  -- algebraic identity.
  have h2v : 0 < 2*v := by positivity
  rw [thetaModulus_sqrt h2v]
  unfold thetaModulus
  rw [thetaTwo_duplication hv,thetaThree_duplication hv]
  have ha : thetaThree (2*v) ≠ 0 := (gaussianTheta_positive 0 h2v).ne'
  have hd : thetaThree (2*v)^2+thetaTwo (2*v)^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (gaussianTheta_positive 0 h2v)) (sq_nonneg _)).ne'
  field_simp [ha,hd]

/--
The normalized elliptic integral is invariant under theta duplication.

The identity `PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v)/thetaThree v^2 =
PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus (2*v))/thetaThree (2*v)^2`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem theta_elliptic_duplication {v : ℝ} (hv : 0 < v) :
    PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v)/thetaThree v^2 =
      PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus (2*v))/thetaThree (2*v)^2 := by
  -- Clear the denominators using the available nonzero hypotheses, then verify the remaining
  -- algebraic identity.
  have h2v : 0 < 2*v := by positivity
  rw [thetaModulus_landen hv,PersymmetricExtremals.Operators.SineJacobi.ellipticK_landen
    (thetaModulus_positive h2v).le (thetaModulus_lt_one h2v),thetaThree_duplication hv]
  unfold thetaModulus
  have ha : thetaThree (2*v) ≠ 0 := (gaussianTheta_positive 0 h2v).ne'
  have hd : thetaThree (2*v)^2+thetaTwo (2*v)^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (gaussianTheta_positive 0 h2v)) (sq_nonneg _)).ne'
  field_simp [ha,hd]

/--
The limit `Tendsto thetaModulus
atTop (𝓝 0)`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaModulus_tendsto_zero : Tendsto thetaModulus atTop (𝓝 0) := by
  have h := (thetaTwo_tendsto_zero.pow 2).div (thetaThree_tendsto_one.pow 2) (by norm_num)
  convert h using 1
  · rfl
  · norm_num

/--
The complete elliptic integral equals pi/2 times theta_3 squared. The proof iterates the
Landen identity and takes the Gaussian limit.

The identity `PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v) = (π/2)*thetaThree v^2`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem theta_ellipticK {v : ℝ} (hv : 0 < v) :
    PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus v) = (π/2)*thetaThree v^2 := by
  -- Induct on `j`; the recursive step uses the previous-stage assertion.
  let F (w : ℝ) := PersymmetricExtremals.Operators.SineJacobi.ellipticK (thetaModulus w)/thetaThree w^2
  -- Record the convergence hF with its source filter and target limit before taking limits in
  -- the subsequent identities/bounds.
  have hF : Tendsto F atTop (𝓝 (π/2)) := by
    have hK := (PersymmetricExtremals.Operators.SineJacobi.ellipticK_continuousAt (k:=0) (by norm_num)).tendsto.comp
      thetaModulus_tendsto_zero
    convert hK.div (thetaThree_tendsto_one.pow 2) (by norm_num) using 1
    · rfl
    · simp
  have hi (j : ℕ) : F (2^j*v) = F v := by
    induction j with
    | zero => simp
    | succ j hj =>
      rw [pow_succ,show (2:ℝ)^j*2*v = 2*(2^j*v) by ring]
      exact (theta_elliptic_duplication (by positivity : 0<(2:ℝ)^j*v)).symm.trans hj
  -- Record the convergence hd with its source filter and target limit before taking limits in
  -- the subsequent identities/bounds.
  have hd : Tendsto (fun j : ℕ => (2:ℝ)^j*v) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hv
  have he : F v = π/2 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun j => (hi j).symm)) (hF.comp hd)
  exact (div_eq_iff (sq_pos_of_pos (gaussianTheta_positive 0 hv)).ne').mp he

end
end PersymmetricExtremals.Chains.SineContinuum
