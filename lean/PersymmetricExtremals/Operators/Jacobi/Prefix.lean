import PersymmetricExtremals.Operators.Jacobi.Basic

/-! The maximum property, including empty blocks.
-/
namespace PersymmetricExtremals.Operators.Prefix
noncomputable section
open Polynomial Polynomial.Chebyshev
open scoped Matrix

/-- The Jacobi data; site zero has no left coupling. -/
def jacobiData : JacobiData where
  b := fun _ => 0
  aSq := fun s => if s = 0 then 0 else if s = 1 then 1 / 2 else 1 / 4

/-- The identity `jacobiData.b s = 0`. -/
@[simp] theorem jacobiData_b (s : ℕ) : jacobiData.b s = 0 := rfl
/-- The identity `jacobiData.aSq 1 = 1 / 2`. -/
@[simp] theorem jacobiData_aSq_one : jacobiData.aSq 1 = 1 / 2 := rfl

end
end PersymmetricExtremals.Operators.Prefix
