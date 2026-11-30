import PersymmetricExtremals.Chains.SineContinuum.AxisRNomeBoundary

/-! Bounds on the first two derivatives of the squared Legendre mode. -/

namespace PersymmetricExtremals.Chains.SineContinuum

noncomputable section

open Real

theorem axisLegendreW_derivative_control (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u > 0,
      |deriv (axisLegendreW n) u| ≤
        cosh u/sinh u*axisLegendreW n u+2*C*realLegendreQ n (cosh u) ∧
      |deriv (deriv (axisLegendreW n)) u| ≤
        ((cosh u/sinh u)^2+2*((n:ℝ)+1/2)^2+1/(2*sinh u^2))*axisLegendreW n u+
          4*C^2/sinh u := by
  obtain ⟨C,hC,hQ⟩ := realLegendreQ_derivative_resolvent_bound n
  refine ⟨C,hC,?_⟩
  intro u hu
  let y := axisLegendreMode n u
  let Q := realLegendreQ n (cosh u)
  let S := sinh u
  let v := sqrt S
  let A := cosh u/(2*S)
  let B := C/v
  let N := (n:ℝ)+1/2
  have hS : 0 < S := sinh_pos_iff.mpr hu
  have hv : 0 < v := sqrt_pos.mpr hS
  have hVS : v^2 = S := sq_sqrt hS.le
  have hQ₀ : 0 < Q := realLegendreQ_cosh_pos n hu
  have hY : y = v*Q := rfl
  have hy₀ : 0 < y := hY ▸ mul_pos hv hQ₀
  have hDep : |deriv (realLegendreQ n) (cosh u)| ≤ C/S^2 := by
    have he : cosh u^2-1=S^2 := by dsimp [S]; linarith only [cosh_sq_sub_sinh_sq u]
    simpa only [he] using hQ _ (one_lt_cosh.mpr hu.ne')
  have hA₀ : 0 < A := div_pos (cosh_pos _) (mul_pos two_pos hS)
  have hB₀ : 0 < B := div_pos hC hv
  have hDY : |deriv (axisLegendreMode n) u| ≤ A*y+B := by
    rw [axisLegendreMode_deriv_formula n hu]
    change |A*y+(v*S)*deriv (realLegendreQ n) (cosh u)| ≤ A*y+B
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (mul_pos hA₀ hy₀),abs_mul,abs_of_pos (mul_pos hv hS)]
    apply add_le_add le_rfl
    calc
      _ ≤ (v*S)*(C/S^2) := mul_le_mul_of_nonneg_left hDep (mul_pos hv hS).le
      _ = B := by
        dsimp [B]
        rw [← hVS]
        field_simp [hv.ne']
  constructor
  · rw [axisLegendreW_deriv_formula n hu,abs_mul]
    change |2*y| * |deriv (axisLegendreMode n) u| ≤ cosh u/S*axisLegendreW n u+2*C*Q
    rw [abs_of_pos (mul_pos two_pos hy₀)]
    calc
      _ ≤ 2*y*(A*y+B) := mul_le_mul_of_nonneg_left hDY (mul_pos two_pos hy₀).le
      _ = _ := by
        change 2*y*(A*y+B) = cosh u/S*y^2+2*C*Q
        dsimp only [A,B]
        rw [hY]
        field_simp [hS.ne',hv.ne']
  · have hSq : (deriv (axisLegendreMode n) u)^2 ≤ 2*((A*y)^2+B^2) := by
      rw [← sq_abs (deriv (axisLegendreMode n) u)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hDY 2).trans (by nlinarith [sq_nonneg (A*y-B)])
    have hPot : |N^2-1/(4*S^2)| ≤ N^2+1/(4*S^2) := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg N),abs_neg,abs_of_nonneg (by positivity)])
    rw [axisLegendreW_second_deriv_formula n hu]
    change |2*(deriv (axisLegendreMode n) u)^2+2*(N^2-1/(4*S^2))*y^2| ≤
      ((cosh u/S)^2+2*N^2+1/(2*S^2))*y^2+4*C^2/S
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(deriv (axisLegendreMode n) u)^2),abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg y),abs_of_pos (show (0:ℝ) < 2 from two_pos)]
    calc
      _ ≤ 2*(2*((A*y)^2+B^2))+(2*(N^2+1/(4*S^2)))*y^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hSq two_pos.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPot two_pos.le) (sq_nonneg y))
      _ = _ := by
        dsimp only [A,B]
        rw [← hVS]
        field_simp [hv.ne']
        ring

end

end PersymmetricExtremals.Chains.SineContinuum
