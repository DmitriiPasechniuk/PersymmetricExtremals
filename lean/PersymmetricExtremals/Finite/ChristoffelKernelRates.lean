import PersymmetricExtremals.Finite.ChristoffelDarboux
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace PersymmetricExtremals.Finite.DiscreteMeasure

open Polynomial Real
noncomputable section

variable {n : ℕ} (M : DiscreteMeasure (n+1))

/-- The derivative of the finite kernel in its first variable has the termwise form. -/
theorem christoffelKernel_derivative_sum (m : ℕ) (x y : ℝ) :
    (M.christoffelPolynomial m y).derivative.eval x =
      ∑ j ∈ Finset.range m, (normalizedLeading M.reconstructed j).derivative.eval x *
        (normalizedLeading M.reconstructed j).eval y := by
  unfold christoffelPolynomial
  simp only [derivative_sum,derivative_smul,eval_finsetSum,eval_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Differentiate the finite Christoffel–Darboux identity before dividing by its denominator. -/
theorem christoffel_darboux_derivative {m : ℕ} (hm : m≤n) (x y : ℝ) :
    let p := normalizedLeading M.reconstructed m
    let q := normalizedLeading M.reconstructed (m-1)
    let K := M.christoffelPolynomial m y
    K.eval x+(x-y)*K.derivative.eval x =
      recurrenceLink M.reconstructed m *
        (p.derivative.eval x*q.eval y-q.derivative.eval x*p.eval y) := by
  intro p q K
  let a := recurrenceLink M.reconstructed m
  have he : (fun t : ℝ => a*(p.eval t*q.eval y-q.eval t*p.eval y)) =
      (fun t : ℝ => (t-y)*K.eval t) := funext fun t => (M.christoffel_darboux hm t y).symm
  have h₁ := (((p.hasDerivAt x).mul_const (q.eval y)).sub
    ((q.hasDerivAt x).mul_const (p.eval y))).const_mul a
  change HasDerivAt (fun t : ℝ => a*(p.eval t*q.eval y-q.eval t*p.eval y)) _ x at h₁
  rw [he] at h₁
  have h₂ := ((hasDerivAt_id x).sub_const y).mul (K.hasDerivAt x)
  simpa only [id_eq,one_mul] using h₂.unique h₁

private theorem weighted_abs_sub_products {s U T u v x y : ℝ}
    (hs : 0≤s) (hU : 0≤U) (hu : s*|u|≤U) (hv : s*|v|≤U)
    (hx : |x|≤T) (hy : |y|≤T) : s*|u*x-v*y|≤2*U*T := by
  have hMul {z t : ℝ} (hz : s*|z|≤U) (ht : |t|≤T) : s*(|z| *|t|)≤U*T := by
    rw [←mul_assoc]
    exact mul_le_mul hz ht (abs_nonneg _) hU
  calc
    _ ≤ s*(|u*x|+|v*y|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hs
    _ = s*(|u| *|x|)+s*(|v| *|y|) := by rw [abs_mul,abs_mul,mul_add]
    _ ≤ U*T+U*T := add_le_add (hMul hu hx) (hMul hv hy)
    _ = _ := by ring

/-- The separated Christoffel–Darboux bounds include the derivative of the denominator. -/
theorem christoffel_darboux_scaled_bounds {m : ℕ} (hm : m≤n) {x y s B T D : ℝ}
    (hs : 0≤s) (hB : 0≤B) (hT : 0≤T) (hD : 1≤D) (hsep : (1/3:ℝ)≤|x-y|)
    (ha : recurrenceLink M.reconstructed m≤B)
    (hpol : ∀ j ∈ ({m-1,m} : Finset ℕ),
      let p := normalizedLeading M.reconstructed j
      s*|p.eval x|≤B ∧ s*|p.derivative.eval x|≤B*D ∧ |p.eval y|≤T) :
    s*|M.christoffelKernel m x y|≤6*B^2*T ∧
      s*|(M.christoffelPolynomial m y).derivative.eval x|≤24*B^2*T*D := by
  let p := normalizedLeading M.reconstructed m
  let q := normalizedLeading M.reconstructed (m-1)
  let K := M.christoffelPolynomial m y
  let a := recurrenceLink M.reconstructed m
  let A := a*(p.eval x*q.eval y-q.eval x*p.eval y)
  let E := a*(p.derivative.eval x*q.eval y-q.derivative.eval x*p.eval y)
  have hp : s*|p.eval x|≤B ∧ s*|p.derivative.eval x|≤B*D ∧ |p.eval y|≤T := hpol m (by simp)
  have hq : s*|q.eval x|≤B ∧ s*|q.derivative.eval x|≤B*D ∧ |q.eval y|≤T := hpol (m-1) (by simp)
  have ha₀ : 0≤a := by unfold a recurrenceLink; split_ifs <;> positivity
  have hD₀ : 0≤D := zero_le_one.trans hD
  have hA : s*|A|≤2*B^2*T := by
    unfold A
    rw [abs_mul,abs_of_nonneg ha₀,mul_left_comm s a]
    have h := weighted_abs_sub_products hs hB hp.1 hq.1 hq.2.2 hp.2.2
    calc
      _ ≤ B*(2*B*T) := mul_le_mul ha h (mul_nonneg hs (abs_nonneg _)) hB
      _ = _ := by ring
  have hE : s*|E|≤2*B^2*T*D := by
    unfold E
    rw [abs_mul,abs_of_nonneg ha₀,mul_left_comm s a]
    have h := weighted_abs_sub_products hs (mul_nonneg hB hD₀)
      hp.2.1 hq.2.1 hq.2.2 hp.2.2
    calc
      _ ≤ B*(2*(B*D)*T) := mul_le_mul ha h (mul_nonneg hs (abs_nonneg _)) hB
      _ = _ := by ring
  have unfoldA : (x-y)*K.eval x=A := M.christoffel_darboux hm x y
  have unfoldE : (x-y)*K.derivative.eval x=E-K.eval x := by
    have h := M.christoffel_darboux_derivative hm x y
    change K.eval x+(x-y)*K.derivative.eval x=E at h
    linarith only [h]
  have hK : s*|K.eval x|≤6*B^2*T := by
    rw [←unfoldA,abs_mul] at hA
    have h := mul_le_mul_of_nonneg_right hsep (mul_nonneg hs (abs_nonneg (K.eval x)))
    linarith only [h,hA]
  refine ⟨hK,?_⟩
  have hDer := calc
    s*|(x-y)*K.derivative.eval x| = s*|E-K.eval x| := by rw [unfoldE]
    _ ≤ s*(|E|+|K.eval x|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hs
    _ ≤ 2*B^2*T*D+6*B^2*T := by rw [mul_add]; exact add_le_add hE hK
    _ ≤ 8*B^2*T*D := by
      nlinarith only [mul_le_mul_of_nonneg_left hD (show 0≤6*B^2*T by positivity)]
  rw [abs_mul] at hDer
  have h := mul_le_mul_of_nonneg_right hsep (mul_nonneg hs (abs_nonneg (K.derivative.eval x)))
  linarith only [h,hDer]

/-- The central kernel and its derivative use only the number of retained summands. -/
theorem christoffel_termwise_scaled_bounds (m : ℕ) {x y s B T D : ℝ}
    (hs : 0≤s) (hB : 0≤B) (hD : 0≤D)
    (hpol : ∀ j<m,
      let p := normalizedLeading M.reconstructed j
      s*|p.eval x|≤B ∧ s*|p.derivative.eval x|≤B*D ∧ |p.eval y|≤T) :
    s*|M.christoffelKernel m x y|≤m*B*T ∧
      s*|(M.christoffelPolynomial m y).derivative.eval x|≤m*B*T*D := by
  let p (j : ℕ) := normalizedLeading M.reconstructed j
  have bound {u v : ℕ → ℝ} {A : ℝ} (hA : 0≤A)
      (h : ∀ j<m, s*|u j|≤A ∧ |v j|≤T) :
      s*|∑ j ∈ Finset.range m, u j*v j|≤(m:ℝ)*(A*T) := by
    calc
      _ ≤ s*(∑ j ∈ Finset.range m, |u j*v j|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs
      _ = ∑ j ∈ Finset.range m, s*|u j*v j| := Finset.mul_sum ..
      _ ≤ ∑ _ ∈ Finset.range m, A*T := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨h₁,h₂⟩ := h j (Finset.mem_range.mp hj)
        rw [abs_mul,←mul_assoc]
        exact mul_le_mul h₁ h₂ (abs_nonneg _) hA
      _ = _ := by simp
  constructor
  · rw [M.christoffelKernel_sum]
    exact (bound (u := fun j => (p j).eval x) (v := fun j => (p j).eval y) hB
      (fun j hj => ⟨(hpol j hj).1,(hpol j hj).2.2⟩)).trans_eq (by ring)
  · rw [M.christoffelKernel_derivative_sum]
    exact (bound (u := fun j => (p j).derivative.eval x) (v := fun j => (p j).eval y)
      (mul_nonneg hB hD) (fun j hj => ⟨(hpol j hj).2.1,(hpol j hj).2.2⟩)).trans_eq (by ring)

theorem christoffelMinimizer_eval_derivative (m : ℕ) (x y : ℝ) :
    let Λ := M.christoffelValue m y
    let K := M.christoffelPolynomial m y
    let R := M.christoffelMinimizer m y
    R.eval x=Λ*K.eval x ∧ R.derivative.eval x=Λ*K.derivative.eval x := by
  simp only [christoffelMinimizer,derivative_smul,eval_smul,smul_eq_mul,and_self]

/-- Multiplication by the Christoffel value converts a weighted kernel estimate into
the corresponding square and derivative-product estimates. -/
theorem christoffelMinimizer_mass_bounds {m : ℕ} {x y N w A D : ℝ}
    (hm : 0<m) (hN : 0<N) (hw : 0≤w) (hA : 0≤A)
    (hK : sqrt (N*w)*|M.christoffelKernel m x y|≤A)
    (hK' : sqrt (N*w)*|(M.christoffelPolynomial m y).derivative.eval x|≤A*D) :
    let Λ := M.christoffelValue m y
    let R := M.christoffelMinimizer m y
    w*(R.eval x)^2≤Λ^2*A^2/N ∧ w*|R.eval x*R.derivative.eval x|≤Λ^2*A^2*D/N := by
  let K := M.christoffelPolynomial m y
  let s := sqrt (N*w)
  intro Λ R
  have hΛ : 0<Λ := inv_pos_of_pos (M.christoffelKernel_pos hm y)
  have hs : 0≤s := sqrt_nonneg _
  have hs₂ : s^2=N*w := sq_sqrt (mul_nonneg hN.le hw)
  obtain ⟨hR,hR'⟩ := M.christoffelMinimizer_eval_derivative m x y
  change R.eval x=Λ*K.eval x at hR
  change R.derivative.eval x=Λ*K.derivative.eval x at hR'
  change s*|K.eval x|≤A at hK
  change s*|K.derivative.eval x|≤A*D at hK'
  have hSq : (s*|K.eval x|)^2≤A^2 := pow_le_pow_left₀ (by positivity) hK 2
  have hProd : (s*|K.eval x|)*(s*|K.derivative.eval x|)≤A*(A*D) :=
    mul_le_mul hK hK' (mul_nonneg hs (abs_nonneg _)) hA
  constructor
  · calc
      _ = (Λ^2/N)*(s*|K.eval x|)^2 := by
        rw [hR,mul_pow Λ,mul_pow s,sq_abs,hs₂]
        field_simp [hN.ne']
      _ ≤ (Λ^2/N)*A^2 := mul_le_mul_of_nonneg_left hSq (by positivity)
      _ = _ := by ring
  · calc
      _ = (Λ^2/N)*((s*|K.eval x|)*(s*|K.derivative.eval x|)) := by
        rw [hR,hR']
        simp only [abs_mul,abs_of_pos hΛ]
        rw [show (s*|K.eval x|)*(s*|K.derivative.eval x|)=
          s^2*(|K.eval x| *|K.derivative.eval x|) by ring,hs₂]
        field_simp [hN.ne']
      _ ≤ (Λ^2/N)*(A*(A*D)) := mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = _ := by ring

end

end PersymmetricExtremals.Finite.DiscreteMeasure
