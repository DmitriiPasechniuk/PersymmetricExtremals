import PersymmetricExtremals.Christoffel.MeasureDarboux

namespace PersymmetricExtremals.Christoffel.PolynomialFamily

open Polynomial Set MeasureTheory
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hμ : ∀ᵐ x ∂μ, x∈Icc L 1)

include hμ in
theorem centered_moments {m : ℕ} (P : PolynomialFamily μ (m+1)) (h₀ : 0<m) (y : ℝ) :
    let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
    let p := P.polynomial (Fin.last m)
    let q := P.polynomial j.castSucc
    let a := P.coupling m
    let Λ := P.value m y
    let R := P.minimizer m y
    (∫ x, (x-y)*(R.eval x)^2 ∂μ)=-(Λ^2*a*p.eval y*q.eval y) ∧
      (∫ x, (x-y)^2*(R.eval x)^2 ∂μ)=Λ^2*a^2*((p.eval y)^2+(q.eval y)^2) := by
  let i := Fin.last m
  let j : Fin m := ⟨m-1,Nat.sub_lt h₀ (by decide)⟩
  let p := P.polynomial i
  let q := P.polynomial j.castSucc
  let a := P.coupling m
  let Λ := P.value m y
  let R := P.minimizer m y
  let K := P.kernelPolynomial m y
  let D := a • (q.eval y • p-p.eval y • q)
  have hPK : pairing hμ p K=0 := P.orthogonal_lower hμ i K (P.kernelPolynomial_degree h₀ y)
  have hQK : pairing hμ q K=q.eval y := by
    rw [pairing_comm]
    exact P.reproducing hμ (Nat.le_succ m) y q ((P.degree j.castSucc).trans_lt j.isLt)
  have hNe : i≠j.castSucc := by
    intro h
    have h' := congrArg (fun k : Fin (m+1) => k.val) h
    dsimp only [i,Fin.val_last,Fin.val_castSucc] at h'
    exact (Nat.ne_of_gt j.isLt) h'
  have hPP : pairing hμ p p=1 := by unfold p; rw [P.pairing_eq_ite hμ,ite_eq_left rfl]
  have hQQ : pairing hμ q q=1 := by unfold q; rw [P.pairing_eq_ite hμ,ite_eq_left rfl]
  have hPQ : pairing hμ p q=0 := by unfold p q; rw [P.pairing_eq_ite hμ,ite_eq_right hNe]
  have hQP : pairing hμ q p=0 := by rw [pairing_comm]; exact hPQ
  have hD (x : ℝ) : D.eval x=(x-y)*K.eval x := by
    have H : (x-y)*K.eval x=a*(p.eval x*q.eval y-q.eval x*p.eval y) := P.darboux hμ h₀ x y
    rw [H]
    simp only [D,eval_smul,eval_sub,smul_eq_mul]
    ring
  have hR (x : ℝ) : R.eval x=Λ*K.eval x := by
    change (Λ • K).eval x=_
    rw [eval_smul,smul_eq_mul]
  have hCross : pairing hμ D K=-(a*p.eval y*q.eval y) := by
    simp only [D,pairing_mul_C_left,pairing_sub_left,hPK,hQK,mul_zero,zero_sub]
    ring
  have hSelf : pairing hμ D D=a^2*((p.eval y)^2+(q.eval y)^2) := by
    simp only [D,pairing_mul_C_left,pairing_mul_C_right,pairing_sub_left,pairing_sub_right,
      hPP,hQQ,hPQ,hQP,mul_zero,zero_sub,sub_zero,mul_one]
    ring
  change (∫ x, (x-y)*(R.eval x)^2 ∂μ)=-(Λ^2*a*p.eval y*q.eval y) ∧
    (∫ x, (x-y)^2*(R.eval x)^2 ∂μ)=Λ^2*a^2*((p.eval y)^2+(q.eval y)^2)
  constructor
  · calc
      _ = Λ^2*pairing hμ D K := by
        rw [pairing_eq_integral,←integral_const_mul]
        congr 1
        funext x
        rw [hD,hR]
        ring
      _ = _ := by rw [hCross]; ring
  · calc
      _ = Λ^2*pairing hμ D D := by
        rw [pairing_eq_integral,←integral_const_mul]
        congr 1
        funext x
        rw [hD,hR]
        ring
      _ = _ := by rw [hSelf]; ring

end
end PersymmetricExtremals.Christoffel.PolynomialFamily
