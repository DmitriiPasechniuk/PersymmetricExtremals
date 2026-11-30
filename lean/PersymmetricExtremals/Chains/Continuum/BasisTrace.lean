import PersymmetricExtremals.Chains.Continuum.NuclearNorm
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The trace formula, proved in every Hilbert basis of the feature space.
-/
namespace PersymmetricExtremals.Chains.Continuum
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace BigOperators
set_option backward.isDefEq.respectTransparency false

/-- The instance `SecondCountableTopology FeatureSpace`.
-/
instance : SecondCountableTopology FeatureSpace := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

/-- An orthonormal family in a separable Hilbert space is countable. -/
theorem orthonormal_countable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] {ι : Type*} {u : ι → E} (hu : Orthonormal ℝ u) : Countable ι := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (u i) (1 / 2)) (Metric.ball (u j) (1 / 2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hs := norm_sub_sq_real (u i) (u j)
    rw [hu.norm_eq_one i, hu.norm_eq_one j, hu.inner_eq_zero hij] at hs
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u i-u j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => Metric.nonempty_ball.mpr (by norm_num))

/-- The series identity `HasSum (fun i => inner ℝ (feature x) (b i)^2) 1`. -/
theorem feature_parseval {ι : Type*} (b : HilbertBasis ι ℝ FeatureSpace) (x : ℝ) :
    HasSum (fun i => inner ℝ (feature x) (b i)^2) 1 := by
  have h := b.hasSum_inner_mul_inner (feature x) (feature x)
  simpa only [real_inner_comm (b _) (feature x), ← pow_two, real_inner_self_eq_norm_sq,
    feature_norm, one_pow] using h

/-- The trace formula, proved in every Hilbert basis of the feature space.

The series identity `HasSum (fun i => inner ℝ (b i) (densityOperator m (b
i))) (∫ x, m x)`.
-/
theorem densityOperator_hasSum_trace {ι : Type*} (b : HilbertBasis ι ℝ FeatureSpace)
    {m : ℝ → ℝ} (hm : Integrable m) :
    HasSum (fun i => inner ℝ (b i) (densityOperator m (b i))) (∫ x, m x) := by
  let : Countable ι := orthonormal_countable b.orthonormal
  have hsum (x : ℝ) : HasSum (fun i => m x * inner ℝ (feature x) (b i)^2) (m x) := by
    simpa using (feature_parseval b x).mul_left (m x)
  have habs (x : ℝ) : HasSum (fun i => |m x| * inner ℝ (feature x) (b i)^2) |m x| := by
    simpa using (feature_parseval b x).mul_left |m x|
  have hi := hasSum_integral_of_dominated_convergence
    (F := fun i x => m x * inner ℝ (feature x) (b i)^2)
    (f := m) (μ := volume)
    (fun i x => |m x| * inner ℝ (feature x) (b i)^2)
    (fun i => hm.aestronglyMeasurable.mul
      ((feature_continuous.inner continuous_const).pow 2).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall (fun x => by
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
      exact le_rfl))
    (Filter.Eventually.of_forall (fun x => (habs x).summable))
    (by
      have he : (fun x => ∑' i, |m x| * inner ℝ (feature x) (b i)^2) = (fun x => |m x|) := by
        funext x
        exact (habs x).tsum_eq
      rw [he]
      exact hm.abs)
    (Filter.Eventually.of_forall hsum)
  have he (i : ι) : inner ℝ (b i) (densityOperator m (b i)) =
      ∫ x, m x * inner ℝ (feature x) (b i)^2 := by
    rw [densityOperator_inner hm]
    simp only [pow_two]
  convert hi using 1
  funext i
  exact he i

/-- The identity `(∑' i, inner ℝ (b i) (densityOperator m (b i))) = ∫ x, m x`. -/
theorem densityOperator_trace {ι : Type*} (b : HilbertBasis ι ℝ FeatureSpace)
    {m : ℝ → ℝ} (hm : Integrable m) :
    (∑' i, inner ℝ (b i) (densityOperator m (b i))) = ∫ x, m x :=
  (densityOperator_hasSum_trace b hm).tsum_eq

end
end PersymmetricExtremals.Chains.Continuum
