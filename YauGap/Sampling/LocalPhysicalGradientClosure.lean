module
public import YauGap.Sampling.LocalPhysicalGradientFromValues

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

/-- A genuine smooth chamber gradient remains bounded at its own
one-sided limits. No ambient almost everywhere equality is used. -/
theorem localPhysical_gradient_closure (F : Bool→E (n+2)→ℝ) (hF : ∀s,ContDiff ℝ ∞ (F s))
    (p : E (n+2)) (r Q L : ℝ) (s : Bool)
    (h : ∀ x∈region M c s, x∈localSphereCapSet p r→Q*‖roundGradient (F s) x‖≤L)
    (x : E (n+2)) (hx : x∈closure (region M c s)) (hxB : x∈localSphereCapSet p r) :
    Q*‖roundGradient (F s) x‖≤L := by
  have hC : Continuous (fun y:E (n+2)=>Q*‖roundGradient (F s) y‖) := by
    have hG : Continuous (roundGradient (F s)):=continuous_iff_continuousAt.mpr
      (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hF s).contDiffAt).continuousAt)
    exact continuous_const.mul hG.norm
  have hClosed : IsClosed {y:E (n+2)|Q*‖roundGradient (F s) y‖≤L}:=isClosed_le hC continuous_const
  have hSub : region M c s∩ball p r⊆{y:E (n+2)|Q*‖roundGradient (F s) y‖≤L} :=
    fun y hy=>h y hy.1 ⟨hy.2,by rw [unitSphere_eq_sphere];exact (region_subset M c s hy.1).1⟩
  have hIn : x∈closure (region M c s∩ball p r) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hGap : 0<r-dist x p:=sub_pos.mpr (mem_ball.mp hxB.1)
    obtain ⟨y,hy,hxy⟩:=Metric.mem_closure_iff.mp hx (min ε (r-dist x p)) (lt_min hε hGap)
    have hxy' : dist y x<r-dist x p:=by
      rw [dist_comm y x]
      exact hxy.trans_le (min_le_right _ _)
    refine ⟨y,⟨hy,mem_ball.mpr ((dist_triangle y x p).trans_lt (by linarith))⟩,
      hxy.trans_le (min_le_left _ _)⟩
  exact closure_minimal hSub hClosed hIn

end YauGap.Sampling
