module

public import YauGap.Sampling.LocalSphereConformalFundamental
public import YauGap.Hodge.ZonalPowers

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge
open Filter Set
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

theorem local_roundGradient_tangent (f : E (n+2)→ℝ) (q : E (n+2)) (hq : ‖q‖=1) :
    ⟪roundGradient f q,q⟫_ℝ=0 := by
  unfold roundGradient roundProjection
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hq,one_pow,mul_one,sub_self]

theorem local_roundGradient_mul {f g : E (n+2)→ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) :
    roundGradient (fun y=>f y*g y)=fun q=>f q • roundGradient g q+g q • roundGradient f q := by
  funext q
  have hD := ((hf q).hasFDerivAt.mul (hg q).hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>f y*g y) q=f q • fderiv ℝ g q+g q • fderiv ℝ f q at hD
  let P:=sphereTangentProjection q
  have hP (z : E (n+2)) : roundProjection q z=P z := by
    rw [sphereTangentProjection_apply,roundProjection,real_inner_comm q z]
  simp only [roundGradient,hP,gradient,hD,map_add,map_smul]

theorem local_roundGradient_inner_derivative {f : E (n+2)→ℝ} {q : E (n+2)} (hf : DifferentiableAt ℝ f q)
    {v : E (n+2)} (hv : ⟪q,v⟫_ℝ=0) : fderiv ℝ f q v=⟪roundGradient f q,v⟫_ℝ := by
  rw [←inner_gradient_left,roundGradient,roundProjection,inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]

/-- Exact Leibniz formula for the actual round Laplacian used in the
smooth cap-Dirichlet cutoff. -/
theorem local_roundLaplacian_mul {f g : E (n+2)→ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : E (n+2)) (hq : ‖q‖=1) :
    roundLaplacian (fun y=>f y*g y) q=f q*roundLaplacian g q+
      g q*roundLaplacian f q+2*⟪roundGradient f q,roundGradient g q⟫_ℝ := by
  have hDf : DifferentiableAt ℝ (roundGradient f) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).differentiableAt (by simp)
  have hDg : DifferentiableAt ℝ (roundGradient g) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt).differentiableAt (by simp)
  have hF := hf.differentiable (by simp) q
  have hG := hg.differentiable (by simp) q
  have htF := local_roundGradient_tangent f q hq
  have htG := local_roundGradient_tangent g q hq
  have hFG : DifferentiableAt ℝ (fun y=>f y • roundGradient g y) q := hF.smul hDg
  have hGF : DifferentiableAt ℝ (fun y=>g y • roundGradient f y) q := hG.smul hDf
  unfold roundLaplacian
  rw [local_roundGradient_mul (hf.differentiable (by simp)) (hg.differentiable (by simp)),
    sphereDivergence_add hFG hGF,
    sphereDivergence_smul hDg hF htG,sphereDivergence_smul hDf hG htF,
    local_roundGradient_inner_derivative hF ((real_inner_comm (roundGradient g q) q).trans htG),
    local_roundGradient_inner_derivative hG ((real_inner_comm (roundGradient f q) q).trans htF)]
  rw [real_inner_comm (roundGradient f q) (roundGradient g q)]
  ring

end YauGap.Sampling
