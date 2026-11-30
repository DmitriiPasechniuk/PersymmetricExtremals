import PersymmetricExtremals.Chains.SineContinuum.ThetaSeries
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds


namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Real
set_option backward.isDefEq.respectTransparency false

/--
The term `exp(-π (j+a)² v)` of the Gaussian theta series.
-/
def gaussianThetaTerm (a v : ℝ) (j : ℤ) : ℝ := exp (-π*((j:ℝ)+a)^2*v)
/--
The Gaussian theta series `∑_{j ∈ ℤ} exp(-π (j+a)² v)`.
-/
def gaussianTheta (a v : ℝ) : ℝ := ∑' j : ℤ, gaussianThetaTerm a v j

/--
Summability for every real characteristic, from mathlib's Gaussian theta bounds.

Summability: `Summable (gaussianThetaTerm a v)`.
-/
theorem gaussianTheta_summable (a : ℝ) {v : ℝ} (hv : 0 < v) :
    Summable (gaussianThetaTerm a v) := by
  have h := HurwitzKernelBounds.summable_f_int 0 a hv
  convert h using 1
  funext j
  simp [HurwitzKernelBounds.f_int,gaussianThetaTerm]

/--
The bound `0 < gaussianTheta a v`.
-/
theorem gaussianTheta_positive (a : ℝ) {v : ℝ} (hv : 0 < v) : 0 < gaussianTheta a v :=
  (exp_pos _).trans_le ((gaussianTheta_summable a hv).le_tsum 0 (fun _ _ => (exp_pos _).le))

/--
Integer translation does not change a Gaussian characteristic.

The identity `gaussianTheta (a+1) v = gaussianTheta a v`.
-/
theorem gaussianTheta_add_one (a v : ℝ) : gaussianTheta (a+1) v = gaussianTheta a v := by
  -- Identify the summands/integrands on their required domain before replacing the sum or
  -- integral.
  unfold gaussianTheta
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun j => gaussianThetaTerm a v j)]
  apply tsum_congr
  intro j
  unfold gaussianThetaTerm
  simp only [Equiv.coe_addRight]
  congr 1
  push_cast
  ring

/--
The two unsigned classical theta constants; theta_4 is represented by sigma_2.
-/
def thetaThree (v : ℝ) : ℝ := gaussianTheta 0 v
/--
The theta constant `θ₂(v)`, the Gaussian theta series with shift `1/2`.
-/
def thetaTwo (v : ℝ) : ℝ := gaussianTheta (1/2) v

/--
The sigma_1 series is the half-characteristic Gaussian theta constant.

The identity `thetaTwo v = 2*exp (-π*v/4)*sigma₁ (exp (-π*v))`.
-/
theorem thetaTwo_sigma₁ {v : ℝ} (hv : 0 < v) :
    thetaTwo v = 2*exp (-π*v/4)*sigma₁ (exp (-π*v)) := by
  -- Prove equality of functions by evaluating both sides at an arbitrary argument.
  have hq : exp (-π*v) < 1 := exp_lt_one_iff.mpr (by nlinarith [pi_pos,hv])
  have hs : HasSum (fun j : ℕ => exp (-π*v/4)*exp (-π*v)^(j*(j+1)))
      (exp (-π*v/4)*sigma₁ (exp (-π*v))) :=
    (sigma₁_summable (exp_pos _).le hq).hasSum.mul_left (exp (-π*v/4))
  have ht (j : ℕ) : exp (-π*v/4)*exp (-π*v)^(j*(j+1)) =
      gaussianThetaTerm (1/2) v (j:ℤ) := by
    rw [← exp_nat_mul,← exp_add]
    unfold gaussianThetaTerm
    congr 1
    push_cast
    ring
  have hnat : HasSum (fun j : ℕ => gaussianThetaTerm (1/2) v (j:ℤ))
      (exp (-π*v/4)*sigma₁ (exp (-π*v))) := by
    simpa only [ht] using hs
  have hneg (j : ℕ) : gaussianThetaTerm (1/2) v (Int.negSucc j) =
      gaussianThetaTerm (1/2) v (j:ℤ) := by
    unfold gaussianThetaTerm
    congr 1
    push_cast
    ring
  have h := hnat.int_rec hnat
  have he : (fun j : ℤ => Int.rec (fun n => gaussianThetaTerm (1/2) v (n:ℤ))
        (fun n => gaussianThetaTerm (1/2) v (n:ℤ)) j) = gaussianThetaTerm (1/2) v := by
    funext j
    cases j with
    | ofNat j => rfl
    | negSucc j => exact (hneg j).symm
  rw [he] at h
  change (∑' j : ℤ, gaussianThetaTerm (1/2) v j) = _
  rw [h.tsum_eq]
  ring

end
end PersymmetricExtremals.Chains.SineContinuum
