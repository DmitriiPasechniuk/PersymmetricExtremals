import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PersymmetricExtremals.Operators.SineJacobi.ProfileDerivatives

/-! Elementary bounds for the normalized complete elliptic integral `(2/π) K(√x)`.
-/
namespace PersymmetricExtremals.Operators.SineJacobi
noncomputable section
open Real Set MeasureTheory

/-- Elliptic integral divided by π/2, with the squared-modulus convention. -/
def ellipticA (x : ℝ) : ℝ := (2/Real.pi)*ellipticK (sqrt x)

/-- The bound `1 ≤ ellipticA x ∧ ellipticA x ≤ 1/sqrt (1-x)`. -/
theorem ellipticA_bounds {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    1 ≤ ellipticA x ∧ ellipticA x ≤ 1/sqrt (1-x) := by
  have hk : |sqrt x| < 1 := by
    rw [abs_of_nonneg (sqrt_nonneg x)]
    simpa using sqrt_lt_sqrt hx.1 hx.2
  have hc := elliptic_integrand_continuous (sqrt x) hk
  have hi := hc.intervalIntegrable (μ := volume) 0 (Real.pi/2)
  have hp := sqrt_pos.mpr (show 0 < 1-x by linarith [hx.2])
  have hl : Real.pi/2 ≤ ellipticK (sqrt x) := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (half_pos pi_pos).le
      (f := fun _ : ℝ => 1) (g := fun theta => 1/sqrt (1-(sqrt x)^2*sin theta^2))
      intervalIntegrable_const hi
      (fun theta _ => by
        rw [le_div_iff₀ (sqrt_pos.mpr (elliptic_den_pos _ theta hk))]
        have hs := sqrt_le_sqrt (show 1-(sqrt x)^2*sin theta^2 ≤ 1 by nlinarith [sq_nonneg (sqrt x*sin theta)])
        simpa using hs)
    simpa [ellipticK] using hh
  have hu : ellipticK (sqrt x) ≤ (Real.pi/2)*(1/sqrt (1-x)) := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (half_pos pi_pos).le
      hi (f := fun theta => 1/sqrt (1-(sqrt x)^2*sin theta^2))
      (g := fun _ : ℝ => 1/sqrt (1-x)) intervalIntegrable_const
      (fun theta _ => by
        apply one_div_le_one_div_of_le hp
        apply sqrt_le_sqrt
        rw [sq_sqrt hx.1]
        nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_one theta) hx.1])
    simpa [ellipticK] using hh
  unfold ellipticA
  constructor
  · have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2/Real.pi by positivity)
    have he : (2/Real.pi)*(Real.pi/2) = 1 := by field_simp
    rwa [he] at hh
  · have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2/Real.pi by positivity)
    convert hh using 1
    field_simp

end
end PersymmetricExtremals.Operators.SineJacobi
