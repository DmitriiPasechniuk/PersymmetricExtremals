import PersymmetricExtremals.Finite.CosineGroundProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace PersymmetricExtremals.Finite.CosineModel

open Real
noncomputable section

/-- Replace the four sines by their linear arguments in the Perron product. -/
def groundLinearFactor (γ d : ℝ) (j : ℕ) : ℝ :=
  let v := center γ d
  ((j:ℝ)+γ+1/2)*((j:ℝ)+2*v)/(((j:ℝ)+1)*((j:ℝ)+d+1/2))

private theorem product_add_shift_eq_gamma {a : ℝ} (ha : 0<a) (m : ℕ) :
    (∏ j ∈ Finset.range m, ((j:ℝ)+a))=Gamma ((m:ℝ)+a)/Gamma a := by
  induction m with
  | zero => simp only [Finset.prod_range_zero,Nat.cast_zero,zero_add,div_self (Gamma_pos_of_pos ha).ne']
  | succ m ih =>
    have hm : 0<(m:ℝ)+a := by positivity
    rw [Finset.prod_range_succ,ih,
      show ((m.succ:ℕ):ℝ)+a=(m:ℝ)+a+1 by push_cast; ring,
      Gamma_add_one hm.ne']
    ring

theorem ground_linear_product_gamma {γ d : ℝ} (hγ : 0<γ) (hd : 0<d) (m : ℕ) :
    let a := γ+1/2
    let b := 2*center γ d
    let c := d+1/2
    (∏ j ∈ Finset.range m, groundLinearFactor γ d j)=
      (Gamma ((m:ℝ)+a)/Gamma a)*(Gamma ((m:ℝ)+b)/Gamma b)/
      ((Gamma ((m:ℝ)+1)/Gamma 1)*(Gamma ((m:ℝ)+c)/Gamma c)) := by
  dsimp only
  have hA : 0<γ+1/2 := by positivity
  have hB : 0<2*center γ d := by unfold center; positivity
  have hC : 0<d+1/2 := by positivity
  simp only [groundLinearFactor,add_assoc,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    product_add_shift_eq_gamma hA,product_add_shift_eq_gamma hB,
    product_add_shift_eq_gamma zero_lt_one,product_add_shift_eq_gamma hC]

end
end PersymmetricExtremals.Finite.CosineModel
