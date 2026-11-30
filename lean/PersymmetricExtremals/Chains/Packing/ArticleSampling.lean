import PersymmetricExtremals.Chains.Packing.ArticleGeometry
import PersymmetricExtremals.Chains.Continuum.Sampling
import PersymmetricExtremals.Chains.Continuum.SingularPerturbation
import PersymmetricExtremals.Chains.Sobolev.IntervalSampling

namespace PersymmetricExtremals.Chains.Packing

open Continuum Sobolev MeasureTheory Real Set
open scoped BigOperators InnerProductSpace Interval
noncomputable section

variable {n : ℕ} {J : Chains.Jacobi n} {gap : ℝ}
  (P : Representation J.green gap) (hn : 0 < n)

/-- The finite measure carrying both sample locations in the packing proof. -/
def samplingMeasure : Measure (ℝ × ℝ) := (P.blocks hn).coupling P.point

instance : IsFiniteMeasure (samplingMeasure P hn) := by unfold samplingMeasure; infer_instance

def sampleX : H1 →L[ℝ] Lp ℝ 2 (samplingMeasure P hn) :=
  samplingOperator (samplingMeasure P hn) Prod.fst measurable_fst

def sampleZ : H1 →L[ℝ] Lp ℝ 2 (samplingMeasure P hn) :=
  samplingOperator (samplingMeasure P hn) Prod.snd measurable_snd

theorem sampleX_ae (u : H1) :
    sampleX P hn u =ᵐ[samplingMeasure P hn] fun z => packingRep u z.1 :=
  samplingOperator_ae _ _ _ _

theorem sampleZ_ae (u : H1) :
    sampleZ P hn u =ᵐ[samplingMeasure P hn] fun z => packingRep u z.2 :=
  samplingOperator_ae _ _ _ _

theorem sampleX_gram :
    (sampleX P hn).adjoint ∘L sampleX P hn = densityOperator (P.density hn) :=
  (samplingOperator_gram _ _ _).trans ((P.blocks hn).coupling_first_operator P.point)

theorem sampleZ_gram :
    (sampleZ P hn).adjoint ∘L sampleZ P hn = atomicOperator (Jacobi.atomicWeight J) P.point := by
  rw [sampleZ, samplingOperator_gram, samplingMeasure, Blocks.coupling_second_operator]
  congr 1
  funext i
  exact P.blocks_weight hn i

/-- The joint sampling measure is the sum of uniformly distributed interval
cells of mass `dᵢ/n²`, paired with the Dirac measure at the given center.
The half-open intervals give the same Lebesgue restrictions as the closed intervals. -/
theorem samplingMeasure_eq_uniform_cells :
    samplingMeasure P hn = ∑ i : Fin n, Real.toNNReal (J.green i i/(n:ℝ)^2) •
      (Real.toNNReal ((P.right i - P.left i)⁻¹) •
        (volume.restrict (Icc (P.left i) (P.right i))).map (fun x : ℝ => (x,P.point i))) := by
  unfold samplingMeasure Blocks.coupling
  apply Finset.sum_congr rfl
  intro i _
  unfold Blocks.couplingCell
  change Real.toNNReal ((J.green i i/(n:ℝ))^2) •
    (volume.restrict (Ioc (P.left i) (P.right i))).map (fun x : ℝ => (x,P.point i)) = _
  rw [restrict_Ioc_eq_restrict_Icc, smul_smul, ← Real.toNNReal_mul, P.length]
  congr 2
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  field_simp [hnR.ne', (P.diagonal_pos i).ne']
  exact div_nonneg (P.diagonal_pos i).le (sq_nonneg _)

private theorem norm_sample_difference_sq (u : H1) :
    ‖(sampleX P hn - sampleZ P hn) u‖^2 =
      ∑ i : Fin n, (J.green i i / (n : ℝ))^2 *
        ∫ x in Ioc (P.left i) (P.right i), (packingRep u x - packingRep u (P.point i))^2 := by
  let f := packingRep u
  have hf : Continuous f := continuous_const.mul (H1.continuous_rep u)
  have h : ∀ᵐ z ∂samplingMeasure P hn, ((sampleX P hn - sampleZ P hn) u) z = f z.1 - f z.2 := by
    change ∀ᵐ z ∂samplingMeasure P hn, (sampleX P hn u - sampleZ P hn u) z = _
    filter_upwards [Lp.coeFn_sub (sampleX P hn u) (sampleZ P hn u),
      sampleX_ae P hn u, sampleZ_ae P hn u] with z hz hx hy
    rw [hz, Pi.sub_apply, hx, hy]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ z, (f z.1 - f z.2)^2 ∂samplingMeasure P hn := by
      apply integral_congr_ae
      filter_upwards [h] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, pow_two]
    _ = _ :=
      (P.blocks hn).coupling_integral P.point _ (((hf.comp continuous_fst).sub
        (hf.comp continuous_snd)).pow 2)

private theorem interval_cost (u : H1) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (∫ x in Ioc a b, (packingRep u x-packingRep u c)^2) ≤
      (b-a)^2/2 * ∫ t in Ioc a b, (packingSlope u t)^2 := by
  rw [← intervalIntegral.integral_of_le (hac.trans hcb), ← intervalIntegral.integral_of_le (hac.trans hcb)]
  exact (packingRep_interval_difference u hac hcb).trans (packingRep_interval_moments u hac hcb)

theorem sample_difference_sq_over_intervals (u : H1) :
    ‖(sampleX P hn - sampleZ P hn) u‖^2 ≤
      ∑ i : Fin n, (J.green i i/(n:ℝ)^2) * ((P.right i-P.left i)/2) *
        (∫ t in Ioc (P.left i) (P.right i), (packingSlope u t)^2) := by
  rw [norm_sample_difference_sq P hn]
  apply Finset.sum_le_sum
  intro i _
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd : J.green i i ≠ 0 := (P.diagonal_pos i).ne'
  have hi := mul_le_mul_of_nonneg_left (interval_cost u (P.point_mem i).1 (P.point_mem i).2)
    (sq_nonneg (J.green i i/(n:ℝ)))
  have he : (J.green i i/(n:ℝ))^2 * ((P.right i-P.left i)^2/2) =
      (J.green i i/(n:ℝ)^2) * ((P.right i-P.left i)/2) := by
    rw [P.length]
    field_simp [hnR.ne', hd]
  rwa [← mul_assoc, he] at hi

include hn in
theorem sample_difference_sq_over_line (u : H1) :
    (∑ i : Fin n, (J.green i i/(n:ℝ)^2) * ((P.right i-P.left i)/2) *
      (∫ t in Ioc (P.left i) (P.right i), (packingSlope u t)^2)) ≤
      (1/(2*(n:ℝ)^2)) * (∫ t, (packingSlope u t)^2) ∧
    (1/(2*(n:ℝ)^2)) * (∫ t, (packingSlope u t)^2) ≤ ‖u‖^2/(n:ℝ)^2 := by
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let f x := (packingSlope u x)^2
  have hf : Integrable f := packingSlope_integrable_sq u
  have hmass : (∑ i : Fin n, ∫ x in Ioc (P.left i) (P.right i), f x) ≤ ∫ x, f x := by
    rw [← integral_iUnion_fintype (fun _ => measurableSet_Ioc) P.disjoint (fun _ => hf.integrableOn)]
    exact setIntegral_le_integral hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  constructor
  · calc
      _ = (1/(2*(n:ℝ)^2)) * ∑ i : Fin n, ∫ x in Ioc (P.left i) (P.right i), f x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [P.length]
        have he : (J.green i i/(n:ℝ)^2) * (1/J.green i i/2) = 1/(2*(n:ℝ)^2) := by
          field_simp [hnR.ne', (P.diagonal_pos i).ne']
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  · have hp : 0 ≤ ∫ t, (packingRep u t)^2 := integral_nonneg (fun _ => sq_nonneg _)
    have hE := packing_norm_sq u
    rw [integral_add hf (packingRep_regular u).value_memLp.integrable_sq] at hE
    have hDerivative : (1/2:ℝ) * (∫ t, f t) ≤ ‖u‖^2 := by
      linarith only [hE, hp]
    calc
      _ = (1/(n:ℝ)^2) * ((1/2:ℝ) * ∫ t, f t) := by
        change (1/(2*(n:ℝ)^2)) * (∫ t, f t) = _
        field_simp [hnR.ne']
      _ ≤ (1/(n:ℝ)^2) * ‖u‖^2 := mul_le_mul_of_nonneg_left hDerivative (by positivity)
      _ = _ := by ring

theorem sample_difference_bound :
    ‖sampleX P hn - sampleZ P hn‖ ≤ 1/(n : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound (sampleX P hn - sampleZ P hn) (by positivity)
  intro u
  obtain ⟨h₁,h₂⟩ := sample_difference_sq_over_line P hn u
  have hbound : ‖(sampleX P hn - sampleZ P hn) u‖^2 ≤ (1/(n:ℝ)*‖u‖)^2 := by
    refine (sample_difference_sq_over_intervals P hn u).trans (h₁.trans (h₂.trans_eq ?_))
    rw [mul_pow, div_pow, one_pow]
    ring
  exact le_of_sq_le_sq hbound (by positivity)

end
end PersymmetricExtremals.Chains.Packing
