import PersymmetricExtremals.Finite.NormalizedPolynomials

namespace PersymmetricExtremals.Finite

open Polynomial Operators Chains
noncomputable section

variable {n : ℕ}

/-- The left boundary coupling is zero. All other entries have the
positive square-root convention of the finite Jacobi chain. -/
def recurrenceLink (J : Jacobi (n+1)) (m : ℕ) : ℝ :=
  if m=0 then 0 else Real.sqrt (J.data.aSq m)

@[simp] theorem recurrenceLink_zero (J : Jacobi (n+1)) : recurrenceLink J 0 = 0 := by
  simp [recurrenceLink]

@[simp] theorem recurrenceLink_succ (J : Jacobi (n+1)) (m : ℕ) :
    recurrenceLink J (m+1) = Real.sqrt (J.data.aSq (m+1)) := by
  simp [recurrenceLink]

theorem recurrenceLink_pos {J : Jacobi (n+1)} (hJ : J.Irreducible) {m : ℕ} (hm : m<n) :
    0 < recurrenceLink J (m+1) := by
  rw [recurrenceLink_succ]
  exact Real.sqrt_pos.mpr (hJ (m+1) (by omega) (by omega))

@[simp] theorem normalizedLeading_zero (J : Jacobi (n+1)) : normalizedLeading J 0=1 := by
  simp [normalizedLeading]

theorem normalizedLeading_three_term {J : Jacobi (n+1)} (hJ : J.Irreducible)
    {m : ℕ} (hm : m<n) :
    C (recurrenceLink J (m+1))*normalizedLeading J (m+1) +
      C (J.data.b m)*normalizedLeading J m +
      C (recurrenceLink J m)*normalizedLeading J (m-1) = X*normalizedLeading J m := by
  let a := recurrenceLink J
  let L := J.data.linkProduct
  let P := normalizedLeading J
  have hL (i : ℕ) (hi : i≤n) : L i ≠ 0 := (linkProduct_pos hJ (by omega)).ne'
  have ha (i : ℕ) (hi : i<n) : a (i+1) ≠ 0 := (recurrenceLink_pos hJ hi).ne'
  have hstep (i : ℕ) : L (i+1)=L i*a (i+1) := by
    simp only [L,a,recurrenceLink_succ,JacobiData.linkProduct_succ]
  have hQ (i : ℕ) : P i=C (L i)⁻¹*J.data.leading i := rfl
  have hnext : C (a (m+1))*P (m+1)=C (L m)⁻¹*J.data.leading (m+1) := by
    have he : a (m+1)*(L (m+1))⁻¹=(L m)⁻¹ := by
      rw [hstep]
      field_simp [ha m hm,hL m (by omega)]
    rw [hQ,← mul_assoc,← C_mul,he]
  change C (a (m+1))*P (m+1)+C (J.data.b m)*P m+C (a m)*P (m-1)=X*P m
  rw [hnext]
  rcases m with _ | i
  · simp only [a,recurrenceLink_zero,C_0,zero_mul,add_zero,P,normalizedLeading_zero,mul_one,
      L,JacobiData.linkProduct_zero,inv_one,C_1,one_mul]
    rw [JacobiData.leading_one]
    ring
  have hprev : C (a (i+1))*P i =
      C (L (i+1))⁻¹*(C (J.data.aSq (i+1))*J.data.leading i) := by
    have hs : a (i+1)^2=J.data.aSq (i+1) := by
      dsimp only [a]
      rw [recurrenceLink_succ, Real.sq_sqrt (J.coupling_nonneg _)]
    have he : a (i+1)*(L i)⁻¹=(L (i+1))⁻¹*J.data.aSq (i+1) := by
      rw [hstep,← hs]
      field_simp [ha i (by omega),hL i (by omega)]
    rw [hQ,← mul_assoc,← C_mul,he,C_mul,mul_assoc]
  rw [Nat.succ_sub_one,hprev,hQ (i+1),JacobiData.leading_add_two]
  ring

theorem normalizedLeading_recurrence_eval (J : Jacobi (n+1)) (hJ : J.Irreducible)
    {K : Type*} [CommSemiring K] (f : ℝ →+* K) (z : K) {m : ℕ} (hm : m<n) :
    f (recurrenceLink J (m+1))*(normalizedLeading J (m+1)).eval₂ f z +
      f (J.data.b m)*(normalizedLeading J m).eval₂ f z +
      f (recurrenceLink J m)*(normalizedLeading J (m-1)).eval₂ f z =
      z*(normalizedLeading J m).eval₂ f z := by
  have h := congrArg (fun P : ℝ[X] => P.eval₂ f z) (normalizedLeading_three_term hJ hm)
  simpa only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X] using h

end
end PersymmetricExtremals.Finite
