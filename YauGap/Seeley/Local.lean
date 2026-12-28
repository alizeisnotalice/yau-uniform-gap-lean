module

public import YauGap.Seeley.Extension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Smooth extension from a smaller half-ball -/

@[expose] public noncomputable section

open Filter Set Function Metric
open scoped ContDiff Topology

namespace YauGap.Seeley

open YauGap.Extension

variable {n : ℕ} {i : Fin (n+1)} {b : Bool} {z : E (n+1)}
    {r : ℝ} {u : E (n+1) → ℝ}

theorem halfBall_extension (hr : 0 < r) (hu : ContDiffOn ℝ ∞ u (halfBall i b z r)) :
    ∃ G : E (n+1) → ℝ, ContDiff ℝ ∞ G ∧ EqOn G u (halfBall i b z (r/4)) := by
  let η : ContDiffBump z :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hs : tsupport η ⊆ ball z r := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by change r/2 < r; linarith)
  let f := fun y => η y * u y
  have hf : ContDiffOn ℝ ∞ f {x | x i ∈ ray b} := by
    intro y hy
    by_cases h : y ∈ tsupport η
    · have hm : halfBall i b z r ∈ 𝓝[{x | x i ∈ ray b}] y :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem (hs h))) self_mem_nhdsWithin
      exact η.contDiff.contDiffWithinAt.mul
        ((hu y ⟨ball_subset_closedBall (hs h),hy⟩).mono_of_mem_nhdsWithin hm)
    · have he : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with w hw
        exact (congrArg (fun t : ℝ => t * u w) hw).trans (zero_mul _)
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨G,hG,he⟩ := exists_extension i b hf (show HasCompactSupport f from η.hasCompactSupport.mul_right)
  refine ⟨G,hG,fun y hy => (he hy.2).trans ?_⟩
  rw [show f y = η y * u y from rfl, η.one_of_mem_closedBall hy.1, one_mul]

end YauGap.Seeley
