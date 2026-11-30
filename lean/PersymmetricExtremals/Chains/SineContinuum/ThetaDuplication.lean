import PersymmetricExtremals.Chains.SineContinuum.ThetaLattice
import PersymmetricExtremals.Chains.SineContinuum.GaussianTheta

/-! Duplication formulas for the Gaussian theta series and the theta constants `θ₂`, `θ₃`.
Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Real
set_option backward.isDefEq.respectTransparency false

/--
The identity `gaussianThetaTerm a v (thetaLattice p).1*gaussianThetaTerm a v (thetaLattice
p).2 = gaussianThetaTerm (a+(p.1.val:ℝ)/2) (2*v) p.2.1 * gaussianThetaTerm ((p.1.val:ℝ)/2)
(2*v) p.2.2`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem theta_rotated_gaussian (a v : ℝ) (p : Fin 2 × ℤ × ℤ) :
    gaussianThetaTerm a v (thetaLattice p).1*gaussianThetaTerm a v (thetaLattice p).2 =
      gaussianThetaTerm (a+(p.1.val:ℝ)/2) (2*v) p.2.1 *
        gaussianThetaTerm ((p.1.val:ℝ)/2) (2*v) p.2.2 := by
  -- Rewrite the definitions and library identities explicitly named in the proof, then
  -- discharge the resulting algebraic or order relation.
  unfold gaussianThetaTerm
  rw [← exp_add,← exp_add]
  congr 1
  change -π*((((p.2.1+p.2.2+(p.1.val:ℤ)):ℤ):ℝ)+a)^2*v +
    -π*(((p.2.1-p.2.2:ℤ):ℝ)+a)^2*v = _
  push_cast
  ring

/--
Gaussian theta duplication by an explicit even/odd lattice bijection.

The identity `gaussianTheta a v^2 = gaussianTheta a (2*v)*gaussianTheta 0 (2*v)+
gaussianTheta (a+1/2) (2*v)*gaussianTheta (1/2) (2*v)`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem gaussianTheta_duplication (a : ℝ) {v : ℝ} (hv : 0 < v) :
    gaussianTheta a v^2 = gaussianTheta a (2*v)*gaussianTheta 0 (2*v)+
      gaussianTheta (a+1/2) (2*v)*gaussianTheta (1/2) (2*v) := by
  -- Identify the summands/integrands on their required domain before replacing the sum or
  -- integral.
  have hs := gaussianTheta_summable a hv
  have hp := hs.mul_of_nonneg hs (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  -- Prove the summability hr needed for the later infinite-sum manipulations.
  have hr : Summable (fun p : Fin 2 × ℤ × ℤ =>
      gaussianThetaTerm (a+(p.1.val:ℝ)/2) (2*v) p.2.1 *
        gaussianThetaTerm ((p.1.val:ℝ)/2) (2*v) p.2.2) := by
    have h := thetaLattice.summable_iff.mpr hp
    convert h using 1
    funext p
    exact (theta_rotated_gaussian a v p).symm
  calc
    _ = ∑' p : ℤ × ℤ, gaussianThetaTerm a v p.1*gaussianThetaTerm a v p.2 := by
      rw [pow_two]
      exact hs.tsum_mul_tsum hs hp
    _ = ∑' p : Fin 2 × ℤ × ℤ,
        gaussianThetaTerm (a+(p.1.val:ℝ)/2) (2*v) p.2.1 *
          gaussianThetaTerm ((p.1.val:ℝ)/2) (2*v) p.2.2 := by
      rw [← thetaLattice.tsum_eq]
      exact tsum_congr (theta_rotated_gaussian a v)
    _ = ∑' r : Fin 2, gaussianTheta (a+(r.val:ℝ)/2) (2*v)*gaussianTheta ((r.val:ℝ)/2) (2*v) := by
      rw [hr.tsum_prod]
      apply tsum_congr
      intro r
      have h₁ := gaussianTheta_summable (a+(r.val:ℝ)/2) (mul_pos (by norm_num : (0:ℝ)<2) hv)
      have h₂ := gaussianTheta_summable ((r.val:ℝ)/2) (mul_pos (by norm_num : (0:ℝ)<2) hv)
      exact (h₁.tsum_mul_tsum h₂
        (h₁.mul_of_nonneg h₂ (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le))).symm
    _ = _ := by rw [tsum_fintype,Fin.sum_univ_two]; norm_num

/--
Classical theta_3 duplication at a positive imaginary argument.

The identity `thetaThree v^2 = thetaThree (2*v)^2+thetaTwo (2*v)^2`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaThree_duplication {v : ℝ} (hv : 0 < v) :
    thetaThree v^2 = thetaThree (2*v)^2+thetaTwo (2*v)^2 := by simpa only [thetaThree,thetaTwo,zero_add,← pow_two] using gaussianTheta_duplication 0 hv

/--
Classical theta_2 duplication at a positive imaginary argument.

The identity `thetaTwo v^2 = 2*thetaThree (2*v)*thetaTwo (2*v)`.

Source: Stein and Shakarchi, Fourier Analysis; NIST Digital Library of Mathematical Functions,
Chapter 20 — Poisson summation and Jacobi theta identities.
-/
theorem thetaTwo_duplication {v : ℝ} (hv : 0 < v) :
    thetaTwo v^2 = 2*thetaThree (2*v)*thetaTwo (2*v) := by
  -- Use the identities/estimates `PersymmetricExtremals.Chains.SineContinuum.gaussianTheta_duplication`,
  -- `PersymmetricExtremals.Chains.SineContinuum.gaussianTheta_add_one` with the arguments shown in the
  -- proof.
  have h := gaussianTheta_duplication (1/2) hv
  rw [show (1/2:ℝ)+1/2 = 0+1 by norm_num,gaussianTheta_add_one] at h
  change thetaTwo v^2 = _ at h
  change thetaTwo v^2 = _
  rw [h]
  dsimp [thetaThree,thetaTwo]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
