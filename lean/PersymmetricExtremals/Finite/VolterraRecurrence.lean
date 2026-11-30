import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace PersymmetricExtremals.Finite

noncomputable section

/-- The discrete Wronskian of the polynomial and ground recurrences. -/
def discreteWronskian {K : Type*} [Field K] (a p u : ℕ → K) (m : ℕ) : K :=
  a (m+1)*(u m*p (m+1)-p m*u (m+1))

theorem wronskian_of_three_term {K : Type*} [Field K]
    (a b p u : ℕ → K) (z top : K) (n : ℕ)
    (ha₀ : a 0 = 0)
    (hp : ∀ m < n,
      a (m+1)*p (m+1)+b m*p m+a m*p (m-1)=z*p m)
    (hground : ∀ m < n,
      a (m+1)*u (m+1)+b m*u m+a m*u (m-1)=top*u m) :
    (∀ m : ℕ, m+1<n →
      discreteWronskian a p u (m+1)-discreteWronskian a p u m=(z-top)*u (m+1)*p (m+1)) ∧
    (∀ m : ℕ, m<n → discreteWronskian a p u m=(z-top)*(∑ j ∈ Finset.range (m+1),u j*p j)) := by
  let W := discreteWronskian a p u
  have hW₀ (hn : 0<n) : W 0=(z-top)*u 0*p 0 := by
    have h₁ := hp 0 hn
    have h₂ := hground 0 hn
    rw [ha₀,zero_mul,add_zero] at h₁ h₂
    dsimp only [W,discreteWronskian]
    linear_combination u 0*h₁-p 0*h₂
  have hW (m : ℕ) (hm : m+1<n) : W (m+1)-W m=(z-top)*u (m+1)*p (m+1) := by
    have h₁ := hp (m+1) hm
    have h₂ := hground (m+1) hm
    simp only [Nat.add_sub_cancel] at h₁ h₂
    dsimp only [W,discreteWronskian]
    linear_combination u (m+1)*h₁-p (m+1)*h₂
  have hprefix (m : ℕ) (hm : m<n) :
      W m=(z-top)*(∑ j ∈ Finset.range (m+1), u j*p j) := by
    induction m with
    | zero => simpa only [Nat.zero_add,Finset.sum_range_one,mul_assoc] using hW₀ hm
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm₀ : m<n := lt_of_le_of_lt (Nat.le_succ _) hm
      have hprev := ih hm₀
      have h := hW m hm
      linear_combination h+hprev
  exact ⟨hW,hprefix⟩

/-- Summing the discrete Wronskian converts the three-term recurrence
into its prefix-sum identity. -/
theorem volterra_of_three_term {K : Type*} [Field K]
    (a b p u : ℕ → K) (z top : K) (n : ℕ)
    (ha₀ : a 0 = 0) (hu₀ : u 0 = 1) (hp₀ : p 0 = 1)
    (ha : ∀ m < n, a (m+1) ≠ 0) (hu : ∀ m : ℕ, m ≤ n → u m ≠ 0)
    (hp : ∀ m < n,
      a (m+1)*p (m+1)+b m*p m+a m*p (m-1)=z*p m)
    (hground : ∀ m < n,
      a (m+1)*u (m+1)+b m*u m+a m*u (m-1)=top*u m) :
    ∀ m : ℕ, m ≤ n → p m/u m=1+(z-top)*∑ l ∈ Finset.range m,
      ((∑ j ∈ Finset.range (l+1), u j*p j)/(a (l+1)*u l*u (l+1))) := by
  let W := discreteWronskian a p u
  have hprefix := (wronskian_of_three_term a b p u z top n ha₀ hp hground).2
  have hstep (m : ℕ) (hm : m<n) :
      p (m+1)/u (m+1)-p m/u m =
        (z-top)*((∑ j ∈ Finset.range (m+1),u j*p j)/(a (m+1)*u m*u (m+1))) := by
    have h₀ := ha m hm
    have h₁ := hu m hm.le
    have h₂ := hu (m+1) (Nat.succ_le_of_lt hm)
    have he : p (m+1)/u (m+1)-p m/u m=W m/(a (m+1)*u m*u (m+1)) := by
      dsimp only [W,discreteWronskian]
      field_simp [h₀,h₁,h₂]
    rw [he,show W m=(z-top)*(∑ j ∈ Finset.range (m+1),u j*p j) from hprefix m hm,mul_div_assoc]
  intro m hm
  induction m with
  | zero => simp [hu₀,hp₀]
  | succ m ih =>
    obtain hm' : m<n := Nat.lt_of_succ_le hm
    have hprev := ih hm'.le
    have h := hstep m hm'
    rw [Finset.sum_range_succ]
    linear_combination h+hprev

end
end PersymmetricExtremals.Finite
