import PersymmetricExtremals.Finite.CosineAffine
import PersymmetricExtremals.Finite.NormalizedPolynomialRecurrence

namespace PersymmetricExtremals.Finite

open Polynomial Chains
open CosineModel
noncomputable section

variable {n : ℕ}

theorem recurrenceLink_affine (J : Jacobi (n+1)) {c : ℝ} (hc : 0<c) (e : ℝ) (m : ℕ) :
    recurrenceLink (affine J c e) m=c*recurrenceLink J m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [recurrenceLink_succ,recurrenceLink_succ]
    change Real.sqrt (c^2*J.data.aSq (m+1))=c*Real.sqrt (J.data.aSq (m+1))
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]

private theorem normalizedLeading_recurrence_real (J : Jacobi (n+1)) (hJ : J.Irreducible)
    {m : ℕ} (hm : m<n) (x : ℝ) :
    recurrenceLink J (m+1)*(normalizedLeading J (m+1)).eval x +
      J.data.b m*(normalizedLeading J m).eval x +
      recurrenceLink J m*(normalizedLeading J (m-1)).eval x =
      x*(normalizedLeading J m).eval x := by
  simpa only [Polynomial.eval₂_id,RingHom.id_apply] using
    normalizedLeading_recurrence_eval J hJ (RingHom.id ℝ) x hm

/-- Affine transport of the normalized polynomials of the finite chain. -/
theorem normalizedLeading_eval_affine (J : Jacobi (n+1)) (hJ : J.Irreducible)
    {c : ℝ} (hc : 0<c) (e x : ℝ) {m : ℕ} (hm : m≤n) :
    (normalizedLeading (affine J c e) m).eval x =
      (normalizedLeading J m).eval ((x-e)/c) := by
  let A := affine J c e
  let y := (x-e)/c
  let f (j : ℕ) := (normalizedLeading A j).eval x
  let g (j : ℕ) := (normalizedLeading J j).eval y
  have hA : A.Irreducible := affine_irreducible hJ hc.ne' e
  have hxy : c*y+e=x := by
    dsimp only [y]
    field_simp [hc.ne']
    ring
  change f m=g m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [f,g]
    | succ m =>
      have hm' : m<n := Nat.lt_of_succ_le hm
      have hs : m≤n := hm'.le
      have hf : f m=g m := ih m (Nat.lt_succ_self m) hs
      have hf' : f (m-1)=g (m-1) := ih (m-1) (by omega) (by omega)
      have hdiag : A.data.b m=c*J.data.b m+e := by
        change (if m<n+1 then c*J.data.b m+e else 0)=_
        rw [ite_eq_left (by omega)]
      have hrec : recurrenceLink A (m+1)*f (m+1)+A.data.b m*f m+
          recurrenceLink A m*f (m-1)=x*f m :=
        normalizedLeading_recurrence_real A hA hm' x
      have hbase : recurrenceLink J (m+1)*g (m+1)+J.data.b m*g m+
          recurrenceLink J m*g (m-1)=y*g m :=
        normalizedLeading_recurrence_real J hJ hm' y
      have hLink (j : ℕ) : recurrenceLink A j=c*recurrenceLink J j :=
        recurrenceLink_affine J hc e j
      rw [hLink (m+1),hLink m,hdiag,hf,hf'] at hrec
      apply mul_left_cancel₀ (mul_pos hc (recurrenceLink_pos hJ hm')).ne'
      linear_combination hrec-c*hbase-g m*hxy

end
end PersymmetricExtremals.Finite
