module
public import YauGap.Rotation.IncrementWeakBoundaryRows

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem compensatedHessianJump_chart_general (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {U:Set (LocalModel n)}{X:LocalModel n→V}(hPatch:Patch M U X){x:LocalModel n}(hx:x∈U)
    {g f:Bool→V→ℝ}
    (hg:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (g s) q)
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {ag af G F ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ)
    (hGTrace:∀s,EqOn (g s) ag M)(hFTrace:∀s,EqOn (f s) af M)
    (hG:EqOn G (sphereTraceCharge M c g) M)(hF:EqOn F (sphereTraceCharge M c f) M)
    (hGs:ContDiff ℝ ∞ G)(hFs:ContDiff ℝ ∞ F)
    {N:V→V}(hN:ContDiff ℝ ∞ N)(hNTrace:EqOn N (outwardSphereNormal M c) M)(v:LocalModel n):
    compensatedHessianJump g f ξ (X x) (fderiv ℝ X x v)=
      (fderiv ℝ G (X x) (fderiv ℝ X x v)-ξ (X x)*fderiv ℝ F (X x) (fderiv ℝ X x v)) • outwardSphereNormal M c (X x)+
      (G (X x)-ξ (X x)*F (X x)) • sphereTangentProjection (X x) (fderiv ℝ N (X x) (fderiv ℝ X x v)):=by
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
  have heG: (fun y=>Wg false (X y)-Wg true (X y)) =ᶠ[𝓝 x]
      (fun y=>G (X y) • N (X y)) := by
    filter_upwards [hU] with y hy
    exact (roundGradient_jump_of_common_trace hM hc hg hGTrace hG (hXM y hy)).trans
      (congrArg (fun z=>G (X y) • z) (hNTrace (hXM y hy)).symm)
  have heF: (fun y=>Wf false (X y)-Wf true (X y)) =ᶠ[𝓝 x]
      (fun y=>F (X y) • N (X y)) := by
    filter_upwards [hU] with y hy
    exact (roundGradient_jump_of_common_trace hM hc hf hFTrace hF (hXM y hy)).trans
      (congrArg (fun z=>F (X y) • z) (hNTrace (hXM y hy)).symm)
  have hXd:=hX.differentiableAt (by simp)
  have hGen {b:V→ℝ} (hb:ContDiff ℝ ∞ b) {W:Bool→V→V}
      (hW:∀s,DifferentiableAt ℝ (W s) q)
      (he:(fun y=>W false (X y)-W true (X y))=ᶠ[𝓝 x](fun y=>b (X y) • N (X y))):
      fderiv ℝ (W false) q (fderiv ℝ X x v)-fderiv ℝ (W true) q (fderiv ℝ X x v)=
        b q • fderiv ℝ N q (fderiv ℝ X x v)+fderiv ℝ b q (fderiv ℝ X x v) • N q:=by
    have hL:=((hW false).comp x hXd).hasFDerivAt.sub (((hW true).comp x hXd).hasFDerivAt)
    have hR:=((hb.differentiable (by simp) q).comp x hXd).hasFDerivAt.smul
      ((hN.differentiable (by simp) q).comp x hXd).hasFDerivAt
    change HasFDerivAt (fun y=>W false (X y)-W true (X y)) _ x at hL
    change HasFDerivAt (fun y=>b (X y) • N (X y)) _ x at hR
    have hEq:=congrArg (fun T:LocalModel n→L[ℝ]V=>T v) (he.fderiv_eq (𝕜:=ℝ))
    rw [hL.fderiv,hR.fderiv,
      fderiv_comp x (hW false) hXd,fderiv_comp x (hW true) hXd,
      fderiv_comp x (hb.differentiable (by simp) q) hXd,
      fderiv_comp x (hN.differentiable (by simp) q) hXd] at hEq
    simpa [q] using hEq
  have hNq:N q=outwardSphereNormal M c q:=hNTrace (hXM x hx)
  have hNort:⟪q,outwardSphereNormal M c q⟫_ℝ=0:=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc (hXM x hx)).2.2.1
  let P:=sphereTangentProjection q
  have hPN:P (N q)=outwardSphereNormal M c q:=by
    rw [hNq,sphereTangentProjection_apply,hNort,zero_smul,sub_zero]
  have hGd:=congrArg P (hGen hGs hWg heG)
  have hFd:=congrArg P (hGen hFs hWf heF)
  rw [map_sub,map_add,map_smul,map_smul,hPN] at hGd hFd
  change P (fderiv ℝ (Wg false) q (fderiv ℝ X x v))-P (fderiv ℝ (Wg true) q (fderiv ℝ X x v))-
       ξ q • (P (fderiv ℝ (Wf false) q (fderiv ℝ X x v))-P (fderiv ℝ (Wf true) q (fderiv ℝ X x v)))=_
  rw [hGd,hFd,smul_add,smul_smul,smul_smul,sub_smul,sub_smul]
  abel

end YauGap.Rotation
