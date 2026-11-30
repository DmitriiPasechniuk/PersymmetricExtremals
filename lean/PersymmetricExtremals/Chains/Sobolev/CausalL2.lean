import PersymmetricExtremals.Chains.Sobolev.CausalKernel

/-! The L2 derivative candidate u'=g-u.
Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel. The needed form is proved here.
-/
namespace PersymmetricExtremals.Chains.Sobolev
noncomputable section
open PersymmetricExtremals.Chains.Continuum Set MeasureTheory Real
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Fubini for the weighted square bound. Both row and column kernel masses are one; this gives a
global L2 estimate on the representative.

Integrability: `Integrable (fun z : ℝ × ℝ => causalKernel z.1 z.2*g
z.2^2) (volume.prod volume)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalSquare_integrable_prod (g : FeatureSpace) :
    Integrable (fun z : ℝ × ℝ => causalKernel z.1 z.2*g z.2^2) (volume.prod volume) := by
  have hs : StronglyMeasurable (fun z : ℝ × ℝ => causalKernel z.1 z.2*g z.2^2) :=
    causalKernel_joint_measurable.stronglyMeasurable.mul
      (((Lp.stronglyMeasurable g).comp_measurable measurable_snd).pow 2)
  apply (integrable_prod_iff' hs.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun t => (causalKernel_column_integrable t).mul_const (g t^2))
  · have he (t : ℝ) : (∫ x, ‖causalKernel x t*g t^2‖) = g t^2 := by
      have hn (x : ℝ) : ‖causalKernel x t*g t^2‖ = causalKernel x t*g t^2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (causalKernel_nonneg x t) (sq_nonneg _))]
      simp_rw [hn]
      rw [integral_mul_const, causalKernel_column_mass, one_mul]
    simpa only [he] using (Lp.memLp g).integrable_sq

/-- Integrability: `Integrable (fun x => causalValue g x^2)`.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_square_integrable (g : FeatureSpace) : Integrable (fun x => causalValue g x^2) := by
  apply (causalSquare_integrable_prod g).integral_prod_left.mono'
  · exact (causalValue_continuous g).pow 2 |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact causalValue_sq_bound g x)

/-- The causal representative is square integrable.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations —
one-dimensional H1 representation and reproducing kernel.
-/
theorem causalValue_memLp (g : FeatureSpace) : MemLp (causalValue g) 2 volume :=
  (memLp_two_iff_integrable_sq (causalValue_continuous g).aestronglyMeasurable).mpr
    (causalValue_square_integrable g)

end
end PersymmetricExtremals.Chains.Sobolev
