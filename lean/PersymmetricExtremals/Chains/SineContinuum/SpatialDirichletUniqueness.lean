import PersymmetricExtremals.Chains.SineContinuum.SpatialWeakResidual

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter
open scoped Topology

noncomputable section

private theorem spatialDirichlet_homogeneous_nonpositive (p : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (hf' : ContinuousOn (deriv f) (Ioo 0 1))
    (h0 : f 0=0) (h1 : f 1=0)
    (hODE : ∀ s∈Ioo (0:ℝ) 1, s≠p → HasDerivAt (deriv f) (f s/(4*spatialWeight s^2)) s) :
    ∀ s∈Icc (0:ℝ) 1, f s≤0 := by
  intro s hs
  by_contra! hpos
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hf
  have hrpos : 0<f r := hpos.trans_le (hmax hs)
  have hr' : r∈Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne hr.1 (by intro h; rw [← h,h0] at hrpos; exact (lt_irrefl _ hrpos))
    · exact lt_of_le_of_ne hr.2 (by intro h; rw [h,h1] at hrpos; exact (lt_irrefl _ hrpos))
  have hU : Icc (0:ℝ) 1∈𝓝 r := mem_of_superset (isOpen_Ioo.mem_nhds hr') Ioo_subset_Icc_self
  have hd0 : deriv f r=0 := (hmax.isLocalMax hU).deriv_eq_zero
  have hposAt : {x : ℝ | 0<f x}∈𝓝 r :=
    (hf.continuousAt hU).tendsto (Ioi_mem_nhds hrpos)
  obtain ⟨a,b,hrb,hposI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hposAt
  let u := min b (min 1 (if r<p then p else 1))
  let q := (r+u)/2
  have hru : r<u := by
    unfold u
    rw [lt_min_iff,lt_min_iff]
    refine ⟨hrb.2,hr'.2,?_⟩
    split
    · assumption
    · exact hr'.2
  have hrq : r<q := by dsimp only [q]; linarith
  have hqu : q<u := by dsimp only [q]; linarith
  have hqb : q<b := hqu.trans_le (min_le_left _ _)
  have hq1 : q<1 := hqu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hIncl : Icc r q⊆Ioo 0 1 := fun _ hx => ⟨hr'.1.trans_le hx.1,hx.2.trans_lt hq1⟩
  have hD : ∀ x∈interior (Icc r q), 0<deriv (deriv f) x := by
    rw [interior_Icc]
    intro x hx
    have hxI := hIncl (Ioo_subset_Icc_self hx)
    have hn : x≠p := by
      by_cases h : r<p
      · have hqp : q<p := hqu.trans_le (by
          unfold u
          rw [ite_eq_left h]
          exact (min_le_right _ _).trans (min_le_right _ _))
        exact (hx.2.trans hqp).ne
      · exact ((le_of_not_gt h).trans_lt hx.1).ne'
    have hp : 0<f x := hposI ⟨hrb.1.trans hx.1,hx.2.trans hqb⟩
    rw [(hODE x hxI hn).deriv]
    exact div_pos hp (by have := StringMeasure.bridgeWeight_pos hxI; positivity)
  have hMono' := strictMonoOn_of_deriv_pos (convex_Icc r q) (hf'.mono hIncl) hD
  have hMono := strictMonoOn_of_deriv_pos (convex_Icc r q) (hf.mono (hIncl.trans Ioo_subset_Icc_self)) (by
    rw [interior_Icc]
    intro x hx
    have hlt := hMono' (left_mem_Icc.mpr hrq.le) (Ioo_subset_Icc_self hx) hx.1
    rwa [hd0] at hlt)
  exact (not_lt_of_ge (hmax (Ioo_subset_Icc_self (hIncl (right_mem_Icc.mpr hrq.le)))))
    (hMono (left_mem_Icc.mpr hrq.le) (right_mem_Icc.mpr hrq.le) hrq)

/-- A homogeneous Dirichlet solution vanishes when it is C¹ across the interior pole. -/
theorem spatialDirichlet_homogeneous_zero (p : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (hfDiff : DifferentiableOn ℝ f (Ioo 0 1))
    (hf' : ContinuousOn (deriv f) (Ioo 0 1)) (h0 : f 0=0) (h1 : f 1=0)
    (hODE : ∀ s∈Ioo (0:ℝ) 1, s≠p → HasDerivAt (deriv f) (f s/(4*spatialWeight s^2)) s) :
    EqOn f (fun _ => 0) (Icc 0 1) := by
  have hNeg : EqOn (deriv (-f)) (fun x => -deriv f x) (Ioo (0:ℝ) 1) := by
    intro s hs
    have hd := (hfDiff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    exact hd.hasDerivAt.neg.deriv
  have hN' : ContinuousOn (deriv (-f)) (Ioo (0:ℝ) 1) := (hf'.neg).congr hNeg
  intro s hs
  refine le_antisymm (spatialDirichlet_homogeneous_nonpositive p f hf hf' h0 h1 hODE s hs) ?_
  have h := spatialDirichlet_homogeneous_nonpositive p (-f) hf.neg hN'
    (by simp [h0]) (by simp [h1]) (fun x hx hn => ?_) s hs
  · exact neg_nonpos.mp h
  · have hD := (hODE x hx hn).neg
    rw [← neg_div] at hD
    exact hD.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht => hNeg ht)

/-- A Dirichlet residual has the prescribed cut jump and no derivative jump after subtracting it. -/
def spatialResidualDirichletClass (p : ℝ) (H : ℝ → ℝ) : Prop :=
  let R (s : ℝ) := H s-spatialWeightedCut p s
  H 0=0 ∧ H 1=0 ∧ ContinuousOn R (Icc 0 1) ∧ DifferentiableOn ℝ R (Ioo 0 1) ∧
    ContinuousOn (deriv R) (Ioo 0 1) ∧
    ∀ s∈Ioo (0:ℝ) 1, s≠p → HasDerivAt (deriv R) (H s/(4*spatialWeight s^2)) s

/-- The distributional Dirichlet problem has at most one residual in its piecewise smooth class. -/
theorem spatialResidualDirichlet_unique (p : ℝ) (H₁ H₂ : ℝ → ℝ)
    (h₁ : spatialResidualDirichletClass p H₁) (h₂ : spatialResidualDirichletClass p H₂) :
    EqOn H₁ H₂ (Icc 0 1) := by
  let R₁ (s : ℝ) := H₁ s-spatialWeightedCut p s
  let R₂ (s : ℝ) := H₂ s-spatialWeightedCut p s
  let D (s : ℝ) := R₁ s-R₂ s
  obtain ⟨h₁0,h₁1,h₁C,h₁D,h₁F,h₁E⟩ := h₁
  obtain ⟨h₂0,h₂1,h₂C,h₂D,h₂F,h₂E⟩ := h₂
  have e (s : ℝ) : D s=H₁ s-H₂ s := by dsimp only [D,R₁,R₂]; ring
  have hD : DifferentiableOn ℝ D (Ioo 0 1) := h₁D.sub h₂D
  have hF : EqOn (deriv D) (fun s => deriv R₁ s-deriv R₂ s) (Ioo (0:ℝ) 1) := by
    intro s hs
    have hA : HasDerivAt R₁ (deriv R₁ s) s :=
      ((h₁D s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hB : HasDerivAt R₂ (deriv R₂ s) s :=
      ((h₂D s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    exact (hA.sub hB).deriv
  have hD' : ContinuousOn (deriv D) (Ioo (0:ℝ) 1) := (h₁F.sub h₂F).congr hF
  have hODE (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (hn : s≠p) :
      HasDerivAt (deriv D) (D s/(4*spatialWeight s^2)) s := by
    have h := (h₁E s hs hn).sub (h₂E s hs hn)
    rw [← sub_div,← e] at h
    exact h.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => hF ht)
  have h := spatialDirichlet_homogeneous_zero p D (h₁C.sub h₂C) hD hD'
    (by rw [e,h₁0,h₂0,sub_self]) (by rw [e,h₁1,h₂1,sub_self]) hODE
  exact fun s hs => sub_eq_zero.mp (by simpa only [e] using h hs)

end
end PersymmetricExtremals.Chains.SineContinuum
