module
public import YauGap.Rotation.ProjectedGradientRegularWeightedControls
public import YauGap.Limit.PhysicalHessianBudget
public import YauGap.Hodge.HessianNorm

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory MeasureTheory.Measure Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit Normal

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Remove the artificial origin singularity of the radial extension.
The extension agrees as an actual germ at every point of the sphere. -/
def projectedRegularSmoothRadial (f:V→ℝ):V→ℝ:=
  fun x=>(1-(⟨1/4,1/2,by norm_num,by norm_num⟩:ContDiffBump (0:V)) x)*radialExtension f x

theorem projectedRegular_smoothRadial_contDiff {f:V→ℝ}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (projectedRegularSmoothRadial f):=by
  let β:ContDiffBump (0:V):=⟨1/4,1/2,by norm_num,by norm_num⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq:q=0
  · subst q
    have he:projectedRegularSmoothRadial f=ᶠ[𝓝 (0:V)](fun _=>0):=by
      filter_upwards [ball_mem_nhds (0:V) (show 0<(1/4:ℝ) by norm_num)] with x hx
      change (1-β x)*radialExtension f x=0
      rw [β.one_of_mem_closedBall (ball_subset_closedBall hx),sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiffAt_const.sub β.contDiff.contDiffAt).mul (contDiffAt_radialExtension hq hf.contDiffAt)

theorem projectedRegular_smoothRadial_germ (f:V→ℝ){q:V}(hq:‖q‖=1):
    projectedRegularSmoothRadial f=ᶠ[𝓝 q]radialExtension f:=by
  let β:ContDiffBump (0:V):=⟨1/4,1/2,by norm_num,by norm_num⟩
  filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds (show (1/2:ℝ)<‖q‖ by rw[hq];norm_num))] with x hx
  have h0:β x=0:=β.zero_of_le_dist (by change (1/2:ℝ)≤dist x 0;rw [dist_zero_right];exact hx.le)
  change (1-β x)*radialExtension f x=_
  rw [h0,sub_zero,one_mul]

theorem projectedRegular_smoothRadial_covariant (f:V→ℝ){q:V}(hq:‖q‖=1):
    covariantDerivative (gradient (projectedRegularSmoothRadial f)) q=
      covariantDerivative (gradient (radialExtension f)) q:=by
  have hq0:q≠0:=by intro h;simp [h] at hq
  have he:radialTangentField (gradient (projectedRegularSmoothRadial f))=ᶠ[𝓝 q]
      radialTangentField (gradient (radialExtension f)):=by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show q∈({0}:Set V)ᶜ from hq0)] with x hx
    have hX:x≠0:=hx
    have hG:gradient (projectedRegularSmoothRadial f) (radialRetraction x)=gradient (radialExtension f) (radialRetraction x):=
      congrArg (InnerProductSpace.toDual ℝ V).symm
        ((projectedRegular_smoothRadial_germ f (norm_radialRetraction hX)).fderiv_eq (𝕜:=ℝ))
    unfold radialTangentField
    rw [hG]
  unfold covariantDerivative
  rw [he.fderiv_eq (𝕜:=ℝ)]

end YauGap.Rotation
