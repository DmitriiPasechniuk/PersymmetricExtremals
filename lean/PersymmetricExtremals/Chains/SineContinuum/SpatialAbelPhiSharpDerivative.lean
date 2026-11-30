import PersymmetricExtremals.Chains.SineContinuum.SpatialAbelProfileDerivativeBounds
import Mathlib.Analysis.Asymptotics.Lemmas

namespace PersymmetricExtremals.Chains.SineContinuum

open Real Set Filter Asymptotics
open scoped Topology
noncomputable section

private theorem analyticCoefficient_eventual_bound {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ C > 0, ∀ᶠ v in 𝓝[>] (0:ℝ), ‖f v‖≤C := by
  have h : f =O[𝓝 (0:ℝ)] (fun _ => (1:ℝ)) := hf.continuousAt.isBigO
  obtain ⟨C,hC,hBound⟩ := isBigO_iff'.1 (h.mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  exact ⟨C,hC,hBound.mono fun _ hb => by simpa only [norm_one,mul_one] using hb⟩

private theorem log_weight_comparison {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    let L := (1-log v)^2
    (1:ℝ)≤L ∧ ‖log v‖≤L ∧ ‖log v‖^2≤L := by
  dsimp only
  have hlog := log_nonpos hv.1.le hv.2
  rw [Real.norm_eq_abs,abs_of_nonpos hlog]
  exact ⟨by nlinarith [sq_nonneg (log v)],by nlinarith [sq_nonneg (log v)],by nlinarith⟩

private theorem spatialAbelPhi_iteratedDeriv_near_zero (n : ℕ) :
    ∃ C > 0, ∀ᶠ v in 𝓝[>] (0:ℝ),
      ‖iteratedDeriv n profileAbelPhi v‖≤ C*v^(1/2-(n:ℝ))*(1-log v)^2 := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := spatialAbelPhi_iteratedDeriv_logarithmic n
  obtain ⟨A,hA,hAo⟩ := analyticCoefficient_eventual_bound ha
  obtain ⟨B,hB,hBo⟩ := analyticCoefficient_eventual_bound hb
  obtain ⟨C,hC,hCo⟩ := analyticCoefficient_eventual_bound hc
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [he,hAo,hBo,hCo,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v hV hAv hBv hCv hv
  change iteratedDeriv n profileAbelPhi v =
    v^(1/2-(n:ℝ))*(a v+b v*log v+c v*(log v)^2) at hV
  have hL := log_weight_comparison (Ioo_subset_Ioc_self hv)
  let L := (1-log v)^2
  have hA' : ‖a v‖ ≤ A*L := hAv.trans (le_mul_of_one_le_right hA.le hL.1)
  have hB' : ‖b v*log v‖ ≤ B*L := by
    rw [norm_mul]
    exact mul_le_mul hBv hL.2.1 (norm_nonneg _) hB.le
  have hC' : ‖c v*(log v)^2‖ ≤ C*L := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul hCv hL.2.2 (by positivity) hC.le
  have hP : ‖a v+b v*log v+c v*(log v)^2‖ ≤ (A+B+C)*L := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add hA' hB') hC').trans_eq (by ring)
  rw [hV,norm_mul,Real.norm_of_nonneg (rpow_nonneg hv.1.le _)]
  exact (mul_le_mul_of_nonneg_left hP (rpow_nonneg hv.1.le _)).trans_eq (by ring)

/-- Sharp logarithmic envelopes for every derivative of the profile. -/
theorem spatialAbelPhi_iteratedDeriv_log_bound (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v∈Ioo (0:ℝ) 1,
      ‖iteratedDeriv n profileAbelPhi v‖≤ C*v^(1/2-(n:ℝ))*(1-log v)^2 := by
  obtain ⟨A,hA,hAv⟩ := spatialAbelPhi_iteratedDeriv_near_zero n
  obtain ⟨δ,hδ,hNear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hAv
  obtain ⟨B,hB,hBv⟩ := spatialAbelPhi_iteratedDeriv_power_bound n
  let C := A+B*δ^(-(1/6:ℝ))
  have hTail : 0≤B*δ^(-(1/6:ℝ)) := mul_nonneg hB (rpow_nonneg hδ.le _)
  have hC : 0≤C := add_nonneg hA.le hTail
  refine ⟨C,hC,?_⟩
  intro v hv
  have hR : 0≤v^(1/2-(n:ℝ)) := rpow_nonneg hv.1.le _
  have hL : 1≤(1-log v)^2 := (log_weight_comparison (Ioo_subset_Ioc_self hv)).1
  by_cases hvd : v<δ
  · exact (hNear (show v∈Ioo (0:ℝ) δ from ⟨hv.1,hvd⟩)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hTail) hR) (sq_nonneg _))
  · have hvδ := le_of_not_gt hvd
    have hp := rpow_le_rpow_of_nonpos hδ hvδ (by norm_num : -(1/6:ℝ)≤0)
    have h := hBv v hv
    rw [show (1/3:ℝ)-(n:ℝ)=(1/2-(n:ℝ))+(-(1/6):ℝ) by ring,rpow_add hv.1] at h
    calc
      _ ≤ B*(v^(1/2-(n:ℝ))*v^(-(1/6:ℝ))) := h
      _ ≤ B*(v^(1/2-(n:ℝ))*δ^(-(1/6:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hR) hB
      _ = (B*δ^(-(1/6:ℝ)))*v^(1/2-(n:ℝ)) := by ring
      _ ≤ C*v^(1/2-(n:ℝ)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hR
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hC hR) hL

end
end PersymmetricExtremals.Chains.SineContinuum
