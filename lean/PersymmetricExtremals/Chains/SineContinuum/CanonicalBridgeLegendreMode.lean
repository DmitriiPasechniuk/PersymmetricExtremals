import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgePolynomialGreen
import PersymmetricExtremals.Chains.SineContinuum.CanonicalBridgeFirstMode
import PersymmetricExtremals.Chains.SineContinuum.LegendreNorm

namespace PersymmetricExtremals.Chains.SineContinuum

open Polynomial StringMeasure MeasureTheory Set Filter Real
open scoped Interval InnerProductSpace

noncomputable section

def canonicalBridgeDegree (j : ℕ) : ℝ := (j:ℝ)*(j+1)

def canonicalBridgeModeScale (j : ℕ) : ℝ :=
  sqrt ((2*(j:ℝ)+1)/canonicalBridgeDegree j)

/-- The polynomial numerator (a_j=w^2 P'_j(1-2p)) of a bridge eigenmode. -/
def canonicalBridgeModeNumerator (j : ℕ) : Polynomial ℝ :=
  C (-1/2)*(X-X^2)*(shifted j).derivative

def canonicalBridgeModeValue (j : ℕ) (p : ℝ) : ℝ :=
  -canonicalBridgeModeScale j*bridgeWeight p*(shifted j).derivative.eval p

theorem canonicalBridgeDegree_pos {j : ℕ} (hj : 0 < j) : 0 < canonicalBridgeDegree j :=
  mul_pos (by exact_mod_cast hj) (by positivity)

theorem canonicalBridgeModeNumerator_derivative (j : ℕ) :
    (canonicalBridgeModeNumerator j).derivative =
      C (canonicalBridgeDegree j/2)*shifted j := by
  let degree := canonicalBridgeDegree j
  let P := shifted j
  have h := eq_neg_of_add_eq_zero_left (shifted_sturm j)
  change ((X-X^2)*P.derivative).derivative = -(C degree*P) at h
  unfold canonicalBridgeModeNumerator
  rw [mul_assoc,derivative_mul,derivative_C,zero_mul,zero_add,h]
  calc
    C (-1/2)*(-(C degree*P)) = C ((-1/2)*(-degree))*P := by
      simp only [map_mul,map_neg]
      ring
    _ = C (degree/2)*P := by
      have hc : (-1/2:ℝ)*(-degree) = degree/2 := by ring
      rw [hc]

theorem canonicalBridgeModeValue_formula (j : ℕ) (p : UnitPoint) :
    let z : ℝ := 1-2*(p:ℝ)
    canonicalBridgeModeValue j p =
      canonicalBridgeModeScale j*sqrt (1-z^2)*legendre₁ j z := by
  intro z
  have hw : bridgeWeight p^2 = (p:ℝ)*(1-(p:ℝ)) :=
    sq_sqrt (mul_nonneg p.property.1.le (sub_nonneg.2 p.property.2.le))
  have hz : 1-z^2 = (2*bridgeWeight p)^2 := by
    rw [mul_pow,hw]
    unfold z
    ring
  rw [hz,sqrt_sq (mul_nonneg (by norm_num) (bridgeWeight_pos p.property).le)]
  unfold canonicalBridgeModeValue legendre₁
  rw [show (1-z)/2 = (p:ℝ) by unfold z; ring]
  ring

theorem canonicalBridgeMode_memLp (j : ℕ) :
    MemLp (fun s : UnitPoint => canonicalBridgeModeValue j s) 2 canonicalBridgeMeasure := by
  let v := canonicalBridgeModeValue j
  have hW : Continuous bridgeWeight := by unfold bridgeWeight; fun_prop
  have hv : Continuous v :=
    (continuous_const.mul hW).mul (shifted j).derivative.continuous
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image hv).isBounded
  refine MemLp.of_bound
    (hv.comp continuous_subtype_val).aestronglyMeasurable M (ae_of_all _ fun s => ?_)
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,Real.norm_eq_abs] using
    hM (mem_image_of_mem v (Ioo_subset_Icc_self s.property))

/-- The bridge integral-operator eigenvector defined by the Legendre derivative. -/
def canonicalBridgeLegendreMode (j : ℕ) : BridgeL2 canonicalBridgeMeasure :=
  (canonicalBridgeMode_memLp j).toLp _

theorem canonicalBridgeModeValue_integral {j : ℕ} (hj : 0 < j) (s : UnitPoint) :
    (∫ t : UnitPoint, bridgeKernel s t*canonicalBridgeModeValue j t ∂canonicalBridgeMeasure) =
      (canonicalBridgeDegree j)⁻¹*canonicalBridgeModeValue j s := by
  let A := canonicalBridgeModeNumerator j
  let degree := canonicalBridgeDegree j
  let r := canonicalBridgeModeScale j
  let w := bridgeWeight
  let G (t : UnitPoint) := min (s:ℝ) (t:ℝ)-(s:ℝ)*(t:ℝ)
  have hdegree : degree ≠ 0 := (canonicalBridgeDegree_pos hj).ne'
  have ha0 : A.eval 0 = 0 := by simp [A,canonicalBridgeModeNumerator]
  have ha1 : A.eval 1 = 0 := by simp [A,canonicalBridgeModeNumerator]
  have hA : A.derivative = C (degree/2)*shifted j := canonicalBridgeModeNumerator_derivative j
  have hAA : A.derivative.derivative = C (degree/2)*(shifted j).derivative := by
    rw [hA,derivative_mul,derivative_C,zero_mul,zero_add]
  have hw : w s ≠ 0 := (bridgeWeight_pos s.property).ne'
  have hI : (∫ t : UnitPoint, bridgeKernel s t*canonicalBridgeModeValue j t ∂canonicalBridgeMeasure) =
      ∫ t : UnitPoint, (2*r/(degree*w s))*(G t*(-(A.derivative.derivative.eval (t:ℝ)))) ∂canonicalBridgeMeasure := by
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      have ht : w t ≠ 0 := (bridgeWeight_pos t.property).ne'
      change bridgeKernel s t*canonicalBridgeModeValue j t =
        (2*r/(degree*w s))*(G t*(-(A.derivative.derivative.eval (t:ℝ))))
      rw [hAA,eval_mul,eval_C]
      change (G t/(w s*w t))*(-r*w t*(shifted j).derivative.eval (t:ℝ)) =
        (2*r/(degree*w s))*(G t*(-((degree/2)*(shifted j).derivative.eval (t:ℝ))))
      field_simp [hdegree,hw,ht]
  rw [hI,integral_const_mul,unitDirichlet_polynomial_green A ha0 ha1 s]
  have hwSq : w s^2 = (s:ℝ)*(1-(s:ℝ)) :=
    sq_sqrt (mul_nonneg s.property.1.le (sub_nonneg.2 s.property.2.le))
  have hAs : A.eval (s:ℝ) = (-1/2)*w s^2*(shifted j).derivative.eval (s:ℝ) := by
    unfold A canonicalBridgeModeNumerator
    simp only [eval_mul,eval_C,eval_sub,eval_X,eval_pow]
    rw [hwSq]
    ring
  rw [hAs]
  change (2*r/(degree*w s))*((-1/2)*w s^2*(shifted j).derivative.eval (s:ℝ)) =
    degree⁻¹*(-r*w s*(shifted j).derivative.eval (s:ℝ))
  field_simp [hdegree,hw]

theorem canonicalBridgeLegendreMode_eigen {j : ℕ} (hj : 0 < j) :
    bridgeIntegralOperator canonicalBridgeMeasure (canonicalBridgeLegendreMode j) =
      (canonicalBridgeDegree j)⁻¹ • canonicalBridgeLegendreMode j := by
  let θ := canonicalBridgeMeasure
  let v := canonicalBridgeLegendreMode j
  let degree := canonicalBridgeDegree j
  have hv : v =ᵐ[θ] fun s => canonicalBridgeModeValue j s := (canonicalBridgeMode_memLp j).coeFn_toLp
  apply Lp.ext
  filter_upwards [bridgeIntegralOperator_ae θ v,Lp.coeFn_smul degree⁻¹ v,hv] with s hI hS hV
  rw [hI,hS]
  change (∫ t : UnitPoint, bridgeKernel s t*v t ∂θ) = degree⁻¹*v s
  rw [hV]
  have hEq : (∫ t : UnitPoint, bridgeKernel s t*v t ∂θ) =
      ∫ t : UnitPoint, bridgeKernel s t*canonicalBridgeModeValue j t ∂θ := by
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [ht]
  rw [hEq,canonicalBridgeModeValue_integral hj]

end
end PersymmetricExtremals.Chains.SineContinuum
