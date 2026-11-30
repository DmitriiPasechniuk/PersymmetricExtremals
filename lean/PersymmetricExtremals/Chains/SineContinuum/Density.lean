import PersymmetricExtremals.Chains.SineContinuum.ClosedProfiles
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The sine density on the real line and its square.
-/
namespace PersymmetricExtremals.Chains.SineContinuum
noncomputable section
open Set Real MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- The identity `X '' Ioo (0:ℝ) 1=univ`. -/
theorem X_image_univ : X '' Ioo (0:ℝ) 1=univ :=
  eq_univ_iff_forall.mpr (fun x => X_surjective (mem_univ x))

/-- The change of variables on the entire real line.

The identity `(∫ x, g x)=∫ t in Ioo (0:ℝ) 1, (SineJacobi.phi t)⁻¹*g (X t)`.
-/
theorem coordinate_integral (g : ℝ → ℝ) :
    (∫ x, g x)=∫ t in Ioo (0:ℝ) 1, (SineJacobi.phi t)⁻¹*g (X t) := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun _ ht => (X_derivative ht).hasDerivWithinAt) X_strictMono.monotoneOn g
  rw [X_image_univ,setIntegral_univ] at h
  simpa only [smul_eq_mul] using h

/-- Integrability: `Integrable g ↔ IntegrableOn (fun t => (SineJacobi.phi
t)⁻¹*g (X t)) (Ioo (0:ℝ) 1)`.
-/
theorem coordinate_integrable_iff (g : ℝ → ℝ) :
    Integrable g ↔ IntegrableOn (fun t => (SineJacobi.phi t)⁻¹*g (X t)) (Ioo (0:ℝ) 1) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun _ ht => (X_derivative ht).hasDerivWithinAt) X_strictMono.monotoneOn g
  rw [X_image_univ,integrableOn_univ] at h
  simpa only [smul_eq_mul] using h

/-- The sine density `n = φ ∘ T` on the real line. -/
def n (x : ℝ) : ℝ := SineJacobi.phi (T x)
/-- The squared sine density `n²`. -/
def m (x : ℝ) : ℝ := n x^2

/-- The bound `0 < n x`. -/
theorem n_positive (x : ℝ) : 0 < n x := SineJacobi.phi_pos (T_mem x)
/-- The bound `0 < m x`. -/
theorem m_positive (x : ℝ) : 0 < m x := sq_pos_of_pos (n_positive x)
/-- The identity `sqrt (m x)=n x`. -/
theorem sqrt_m (x : ℝ) : sqrt (m x)=n x := sqrt_sq (n_positive x).le

/-- Continuity: `Continuous n`. -/
theorem n_continuous : Continuous n := phi_continuousOn.comp_continuous T_continuous
  (fun x => ⟨(T_mem x).1.le,(T_mem x).2.le⟩)
/-- Continuity: `Continuous m`. -/
theorem m_continuous : Continuous m := n_continuous.pow 2

/-- The identity `n (X t)=SineJacobi.phi t`. -/
theorem n_X {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : n (X t)=SineJacobi.phi t := by rw [n,T_X ht]
/-- The identity `m (X t)=SineJacobi.phi t^2`. -/
theorem m_X {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : m (X t)=SineJacobi.phi t^2 := by rw [m,n_X ht]

/-- The identity `(SineJacobi.phi t)⁻¹*m (X t)=SineJacobi.phi t`. -/
private theorem integrand_m {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (SineJacobi.phi t)⁻¹*m (X t)=SineJacobi.phi t := by
  rw [m_X ht]
  field_simp

/-- Integrability: `Integrable m`. -/
theorem m_integrable : Integrable m := by
  apply (coordinate_integrable_iff m).mpr
  have hi : IntegrableOn SineJacobi.phi (Icc (0:ℝ) 1) := phi_continuousOn.integrableOn_compact isCompact_Icc
  apply IntegrableOn.congr_fun (hi.mono_set Ioo_subset_Icc_self) _ measurableSet_Ioo
  intro t ht
  exact (integrand_m ht).symm

end
end PersymmetricExtremals.Chains.SineContinuum
