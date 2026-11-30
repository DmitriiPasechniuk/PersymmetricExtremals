import PersymmetricExtremals.Chains.SineContinuum.AxisMode
import PersymmetricExtremals.Chains.SineContinuum.ThetaPeriods

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Filter Set
open scoped Topology

noncomputable section

theorem axisModeAmplitude_sq_hyperbolic {u : ℝ} (hu : 0<u) :
    axisAmplitude u^2=sinh u*(1-axisLambda u) := by
  have hp := axisLambda_mem hu
  have hPower : (axisLambda u ^ (1/4:ℝ))^2=sqrt (axisLambda u) := by
    rw [← rpow_mul_natCast hp.1.le,sqrt_eq_rpow,
      show (1/4:ℝ)*((2:ℕ):ℝ)=1/2 by norm_num]
  rw [axisAmplitude,mul_pow,sq_sqrt (by norm_num),hPower,(axisLambda_hyperbolic hu).2.1]
  field_simp [(sub_pos.mpr hp.2).ne']

theorem axisZeroMode_wronskian {u : ℝ} (hu : 0<u) :
    axisPsiOne u*deriv axisPsiTwo u-deriv axisPsiOne u*axisPsiTwo u= -2/π := by
  let p := axisLambda u
  let A := axisAmplitude u
  have hp := axisLambda_mem hu
  have hS := sinh_pos_iff.mpr hu
  have hW := periodRatio_weightedWronskian hp
  change p*(1-p)*(regularSolution.value p*(-π*regularSolution.firstDerivative (1-p))-
    (π*regularSolution.value (1-p))*regularSolution.firstDerivative p) = -1 at hW
  change axisMode regularSolution u*deriv (axisMode complementarySolution) u-
    deriv (axisMode regularSolution) u*axisMode complementarySolution u= -2/π
  rw [(axisMode_hasDerivAt regularSolution hu).deriv,(axisMode_hasDerivAt complementarySolution hu).deriv,
    (axisLambda_hasDerivAt hu).deriv]
  change A*regularSolution.value p*(deriv axisAmplitude u*complementarySolution.value p+
      A*(complementarySolution.firstDerivative p*(2*p/sinh u)))-
      (deriv axisAmplitude u*regularSolution.value p+
        A*(regularSolution.firstDerivative p*(2*p/sinh u)))*(A*complementarySolution.value p) = _
  calc
    _ = (A^2)*(2*p/sinh u)*
      (regularSolution.value p*complementarySolution.firstDerivative p-
        complementarySolution.value p*regularSolution.firstDerivative p) := by ring
    _ = _ := by
      rw [show A^2=sinh u*(1-p) from axisModeAmplitude_sq_hyperbolic hu]
      change sinh u*(1-p)*(2*p/sinh u)*
        (regularSolution.value p*(-regularSolution.firstDerivative (1-p))-
          regularSolution.value (1-p)*regularSolution.firstDerivative p) = _
      field_simp [hS.ne',pi_ne_zero]
      linear_combination hW

end

end PersymmetricExtremals.Chains.SineContinuum
