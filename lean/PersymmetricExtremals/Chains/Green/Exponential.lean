import PersymmetricExtremals.Chains.Green.Centered
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Fin.Basic

/-! Green coordinates and the exponential factorization of every entry of the inverse matrix.
-/
namespace PersymmetricExtremals.Chains.Jacobi
noncomputable section
open Matrix Real
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} (J : Jacobi N)

/-- Green coordinates anchored at the first site. -/
def position (hN : 0 < N) (i : Fin N) : ℝ :=
  (1/2:ℝ)*log (J.green i i)-log (J.green ⟨0,hN⟩ i)+(1/2:ℝ)*log (J.green ⟨0,hN⟩ ⟨0,hN⟩)

/-- The identity `J.position hN ⟨0,hN⟩ = 0`. -/
@[simp] theorem position_zero (hN : 0 < N) : J.position hN ⟨0,hN⟩ = 0 := by dsimp [position]; ring

/-- The identity `J.position hN j-J.position hN i = (1/2:ℝ)*log (J.green i i*J.green j j/J.green
i j^2)`.
-/
theorem position_difference (hN : 0 < N) (hm : (1-J.matrix).PosDef)
    (hir : J.Irreducible) (i j : Fin N) (hij : i.val ≤ j.val) :
    J.position hN j-J.position hN i =
      (1/2:ℝ)*log (J.green i i*J.green j j/J.green i j^2) := by
  have hi := J.green_entry_pos hm hir i i
  have hj := J.green_entry_pos hm hir j j
  have hf := J.green_entry_pos hm hir i j
  have hi0 := J.green_entry_pos hm hir ⟨0,hN⟩ i
  have hj0 := J.green_entry_pos hm hir ⟨0,hN⟩ j
  have he := congrArg log (J.green_markov hm ⟨0,hN⟩ i j (by simp) hij)
  rw [log_mul hj0.ne' hi.ne', log_mul hi0.ne' hf.ne'] at he
  rw [log_div (mul_pos hi hj).ne' (pow_ne_zero 2 hf.ne'), log_mul hi.ne' hj.ne', log_pow]
  dsimp [position]
  linarith

/-- The spacing formula.

The identity `J.position hN j-J.position hN i = (1/2:ℝ)*log (1+1/J.edgeFlow i)`.
-/
theorem position_spacing (hN : 0 < N) (hm : (1-J.matrix).PosDef)
    (hc : ∀ i < N, J.data.b i = 0) (hir : J.Irreducible)
    (i j : Fin N) (hij : i.val+1 = j.val) :
    J.position hN j-J.position hN i = (1/2:ℝ)*log (1+1/J.edgeFlow i) := by rw [J.position_difference hN hm hir i j (by omega), J.green_neighbor_ratio hm hc hir i j hij]

/-- The Green coordinates are strictly increasing. -/
theorem position_strictMono (hN : 0 < N) (hm : (1-J.matrix).PosDef)
    (hc : ∀ i < N, J.data.b i = 0) (hir : J.Irreducible) : StrictMono (J.position hN) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have he := J.position_spacing hN hm hc hir i.castSucc i.succ (by simp)
  have hp := J.edgeFlow_pos hm hir i.castSucc (by simp)
  have hl : 0 < log (1+1/J.edgeFlow i.castSucc) := log_pos (by
    have := one_div_pos.mpr hp; linarith)
  linarith

/-- The identity `J.green i j = sqrt (J.green i i*J.green j j)*exp (J.position hN i-J.position hN
j)`.
-/
theorem green_exponential_of_le (hN : 0 < N) (hm : (1-J.matrix).PosDef)
    (hir : J.Irreducible) (i j : Fin N) (hij : i.val ≤ j.val) :
    J.green i j = sqrt (J.green i i*J.green j j)*exp (J.position hN i-J.position hN j) := by
  have hi := J.green_entry_pos hm hir i i
  have hj := J.green_entry_pos hm hir j j
  have hf := J.green_entry_pos hm hir i j
  have hd := mul_pos hi hj
  have he := J.position_difference hN hm hir i j hij
  rw [log_div hd.ne' (pow_ne_zero 2 hf.ne'), log_pow] at he
  have hlog : log (J.green i j) =
      log (sqrt (J.green i i*J.green j j)*exp (J.position hN i-J.position hN j)) := by
    rw [log_mul (sqrt_pos.mpr hd).ne' (exp_pos _).ne', log_sqrt hd.le, log_exp]
    linarith
  have hh := congrArg exp hlog
  simpa only [exp_log hf, exp_log (mul_pos (sqrt_pos.mpr hd) (exp_pos _))] using hh

/-- The exponential factorization of every entry of the inverse matrix.

The identity `J.green i j = sqrt (J.green i i*J.green j j)*exp (-|J.position hN i-J.position
hN j|)`.
-/
theorem green_exponential (hN : 0 < N) (hm : (1-J.matrix).PosDef)
    (hc : ∀ i < N, J.data.b i = 0) (hir : J.Irreducible) (i j : Fin N) :
    J.green i j = sqrt (J.green i i*J.green j j)*exp (-|J.position hN i-J.position hN j|) := by
  have hm' := (J.position_strictMono hN hm hc hir).monotone
  by_cases hij : i.val ≤ j.val
  · have he := J.green_exponential_of_le hN hm hir i j hij
    have hp : J.position hN i ≤ J.position hN j := hm' hij
    simpa [abs_of_nonpos (sub_nonpos.mpr hp)] using he
  · rw [J.green_symmetric hm j i, mul_comm (J.green i i), abs_sub_comm]
    have hji : j.val ≤ i.val := by omega
    have he := J.green_exponential_of_le hN hm hir j i hji
    have hp : J.position hN j ≤ J.position hN i := hm' hji
    simpa [abs_of_nonpos (sub_nonpos.mpr hp)] using he

end
end PersymmetricExtremals.Chains.Jacobi
