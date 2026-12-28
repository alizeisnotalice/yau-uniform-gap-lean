module
public import YauGap.Hodge.WeakHessianJump
public import YauGap.Hodge.Gradient
public import YauGap.Hodge.ProductTest

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge YauGap.Separation
namespace YauGap.Rotation

variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

def compensatedHessianJump (g f:Bool→V→ℝ)(ξ:V→ℝ)(q:V):V→L[ℝ]V :=
  (covariantDerivative (gradient (g false)) q-covariantDerivative (gradient (g true)) q)-
    ξ q • (covariantDerivative (gradient (f false)) q-covariantDerivative (gradient (f true)) q)

/-- The actual compensated Hessian jump differentiated along arbitrary
chart-tangent directions: all derivatives of the normal cancel exactly. -/
theorem compensatedHessianJump_chart (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {U:Set (LocalModel n)}{X:LocalModel n→V}(hPatch:Patch M U X){x:LocalModel n}(hx:x∈U)
    {g f:Bool→V→ℝ}
    (hg:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (g s) q)
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {ag af G F ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ)
    (hGTrace:∀s,EqOn (g s) ag M)(hFTrace:∀s,EqOn (f s) af M)
    (hG:EqOn G (sphereTraceCharge M c g) M)(hF:EqOn F (sphereTraceCharge M c f) M)
    (hMult:EqOn G (fun q=>ξ q*F q) M)(v:LocalModel n):
    compensatedHessianJump g f ξ (X x) (fderiv ℝ X x v)=
      (F (X x)*fderiv ℝ ξ (X x) (fderiv ℝ X x v)) • outwardSphereNormal M c (X x):=by
  have hU:∀ᶠ y in 𝓝 x,y∈U:=hPatch.1.mem_nhds hx
  have hXM(y:LocalModel n)(hy:y∈U):X y∈M:=Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩
  have hX:ContDiffAt ℝ ∞ X x:=hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)
  let q:=X x
  have hq1:‖q‖=1:=hM.2.2.1 _ (hXM x hx)
  have hq0:q≠0:=by intro h; simp [h] at hq1
  have hcl(s:Bool):q∈closure (region M c s):=by rw [hc.region_closure hM s]; exact Or.inr (hXM x hx)
  let Wg(s:Bool):V→V:=radialTangentField (gradient (g s))
  let Wf(s:Bool):V→V:=radialTangentField (gradient (f s))
  have hWg(s:Bool):DifferentiableAt ℝ (Wg s) q:=by
    apply (contDiffAt_radialTangentField (k:=1) hq0 ?_).differentiableAt_one
    rw [radialRetraction_eq_self_of_norm_eq_one hq1]
    exact (contDiffAt_sphereGradient_of_contDiffAt (hg s q (hcl s))).of_le (by simp)
  have hWf(s:Bool):DifferentiableAt ℝ (Wf s) q:=by
    apply (contDiffAt_radialTangentField (k:=1) hq0 ?_).differentiableAt_one
    rw [radialRetraction_eq_self_of_norm_eq_one hq1]
    exact (contDiffAt_sphereGradient_of_contDiffAt (hf s q (hcl s))).of_le (by simp)
  have he: (fun y=>Wg false (X y)-Wg true (X y)) =ᶠ[𝓝 x]
      (fun y=>ξ (X y) • (Wf false (X y)-Wf true (X y))) := by
    filter_upwards [hU] with y hy
    change radialTangentField (gradient (g false)) (X y)-radialTangentField (gradient (g true)) (X y)=_
    rw [roundGradient_jump_of_common_trace hM hc hg hGTrace hG (hXM y hy),hMult (hXM y hy)]
    change _=ξ (X y) • (radialTangentField (gradient (f false)) (X y)-radialTangentField (gradient (f true)) (X y))
    rw [roundGradient_jump_of_common_trace hM hc hf hFTrace hF (hXM y hy),smul_smul]
  have hXd:=hX.differentiableAt (by simp)
  have hL:=((hWg false).comp x hXd).hasFDerivAt.sub (((hWg true).comp x hXd).hasFDerivAt)
  have hR:=((hξ.differentiable (by simp) q).comp x hXd).hasFDerivAt.smul
    ((((hWf false).comp x hXd).hasFDerivAt).sub (((hWf true).comp x hXd).hasFDerivAt))
  have hD: fderiv ℝ (Wg false) q (fderiv ℝ X x v)-fderiv ℝ (Wg true) q (fderiv ℝ X x v)=
      ξ q • (fderiv ℝ (Wf false) q (fderiv ℝ X x v)-fderiv ℝ (Wf true) q (fderiv ℝ X x v))+
        fderiv ℝ ξ q (fderiv ℝ X x v) • (Wf false q-Wf true q):=by
    have hEq:=congrArg (fun T:LocalModel n→L[ℝ]V=>T v) (he.fderiv_eq (𝕜:=ℝ))
    change HasFDerivAt (fun y=>Wg false (X y)-Wg true (X y)) _ x at hL
    change HasFDerivAt (fun y=>ξ (X y) • (Wf false (X y)-Wf true (X y))) _ x at hR
    rw [hL.fderiv,hR.fderiv] at hEq
    rw [fderiv_comp x (hWg false) hXd,fderiv_comp x (hWg true) hXd,
      fderiv_comp x (hWf false) hXd,fderiv_comp x (hWf true) hXd,
      fderiv_comp x (hξ.differentiable (by simp) q) hXd] at hEq
    simpa [q] using hEq
  have hJ:Wf false q-Wf true q=F q • outwardSphereNormal M c q:=
    roundGradient_jump_of_common_trace hM hc hf hFTrace hF (hXM x hx)
  have hN:⟪q,outwardSphereNormal M c q⟫_ℝ=0:=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc (hXM x hx)).2.2.1
  let P:=sphereTangentProjection q
  have hPN:P (outwardSphereNormal M c q)=outwardSphereNormal M c q:=by
    rw [sphereTangentProjection_apply,hN,zero_smul,sub_zero]
  have hPD:=congrArg P hD
  rw [map_sub,map_add,map_smul,map_sub,map_smul,hJ,map_smul,hPN] at hPD
  change P (fderiv ℝ (Wg false) q (fderiv ℝ X x v))-
       P (fderiv ℝ (Wg true) q (fderiv ℝ X x v))-
       ξ q • (P (fderiv ℝ (Wf false) q (fderiv ℝ X x v))-P (fderiv ℝ (Wf true) q (fderiv ℝ X x v))) = _
  rw [hPD,add_sub_cancel_left,smul_smul,mul_comm]

end YauGap.Rotation
