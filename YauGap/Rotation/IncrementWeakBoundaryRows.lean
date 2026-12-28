module
public import YauGap.Rotation.IncrementWeakBoundary

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge YauGap.Separation
namespace YauGap.Rotation

variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem compensatedHessianJump_symmetric {g f:Bool→V→ℝ}{q:V}
    (hq:‖q‖=1)(hg:∀s,ContDiffAt ℝ 2 (g s) q)(hf:∀s,ContDiffAt ℝ 2 (f s) q)
    (ξ:V→ℝ)(u v:V):
    ⟪u,compensatedHessianJump g f ξ q v⟫_ℝ=⟪v,compensatedHessianJump g f ξ q u⟫_ℝ:=by
  unfold compensatedHessianJump
  change ⟪u,covariantDerivative (gradient (g false)) q v-covariantDerivative (gradient (g true)) q v-
      ξ q • (covariantDerivative (gradient (f false)) q v-covariantDerivative (gradient (f true)) q v)⟫_ℝ=_
  change _=⟪v,covariantDerivative (gradient (g false)) q u-covariantDerivative (gradient (g true)) q u-
      ξ q • (covariantDerivative (gradient (f false)) q u-covariantDerivative (gradient (f true)) q u)⟫_ℝ
  simp only [inner_sub_right,real_inner_smul_right]
  rw [covariantDerivative_gradient_symm (hg false) hq u v,
      covariantDerivative_gradient_symm (hg true) hq u v,
      covariantDerivative_gradient_symm (hf false) hq u v,
      covariantDerivative_gradient_symm (hf true) hq u v]

theorem compensatedCharge_chart (hM:Hypersurface M)
    {U:Set (LocalModel n)}{X:LocalModel n→V}(hPatch:Patch M U X){x:LocalModel n}(hx:x∈U)
    {G F ξ:V→ℝ}(hG:ContDiff ℝ ∞ G)(hF:ContDiff ℝ ∞ F)(hξ:ContDiff ℝ ∞ ξ)
    (hMult:EqOn G (fun q=>ξ q*F q) M)(v:LocalModel n):
    ⟪surfaceGradient M G (X x)-ξ (X x) • surfaceGradient M F (X x), fderiv ℝ X x v⟫_ℝ =
      F (X x)*fderiv ℝ ξ (X x) (fderiv ℝ X x v):=by
  have hXd: DifferentiableAt ℝ X x := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)).differentiableAt (by simp)
  have hU:∀ᶠ y in 𝓝 x,y∈U:=hPatch.1.mem_nhds hx
  have he : G ∘ X =ᶠ[𝓝 x] (fun y=>ξ (X y)*F (X y)):=by
    filter_upwards [hU] with y hy
    exact hMult (Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩)
  have h:=(((hξ.differentiable (by simp) (X x)).comp x hXd).hasFDerivAt.mul
    ((hF.differentiable (by simp) (X x)).comp x hXd).hasFDerivAt)
  change HasFDerivAt (fun y=>ξ (X y)*F (X y)) _ x at h
  rw [inner_sub_left,real_inner_smul_left,inner_surfaceGradient_chartDiff hPatch hx (hG.differentiable (by simp) _) v,
    inner_surfaceGradient_chartDiff hPatch hx (hF.differentiable (by simp) _) v,he.fderiv_eq (𝕜:=ℝ),h.fderiv,
    fderiv_comp x (hξ.differentiable (by simp) (X x)) hXd,
    fderiv_comp x (hF.differentiable (by simp) (X x)) hXd]
  simp

/-- Exact tangential component of the outward jump of an arbitrary ambient
column. The sign of the distributional surface source is the negative of
this geometric jump. -/
theorem compensatedHessianJump_row (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {U:Set (LocalModel n)}{X:LocalModel n→V}(hPatch:Patch M U X){x:LocalModel n}(hx:x∈U)
    {g f:Bool→V→ℝ}
    (hg:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (g s) q)
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {ag af G F ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ)
    (hGs:ContDiff ℝ ∞ G)(hFs:ContDiff ℝ ∞ F)
    (hGTrace:∀s,EqOn (g s) ag M)(hFTrace:∀s,EqOn (f s) af M)
    (hG:EqOn G (sphereTraceCharge M c g) M)(hF:EqOn F (sphereTraceCharge M c f) M)
    (hMult:EqOn G (fun q=>ξ q*F q) M)(v:LocalModel n)(e:V):
    ⟪fderiv ℝ X x v,compensatedHessianJump g f ξ (X x) e⟫_ℝ =
      ⟪surfaceGradient M G (X x)-ξ (X x) • surfaceGradient M F (X x), fderiv ℝ X x v⟫_ℝ *
        ⟪e,outwardSphereNormal M c (X x)⟫_ℝ:=by
  have hq:X x∈M:=Area.patch_image_subset hPatch Subset.rfl ⟨x,hx,rfl⟩
  have hcl(s:Bool):X x∈closure (region M c s):=by rw [hc.region_closure hM s]; exact Or.inr hq
  rw [compensatedHessianJump_symmetric (hM.2.2.1 _ hq)
    (fun s=>(hg s _ (hcl s)).of_le (by simp)) (fun s=>(hf s _ (hcl s)).of_le (by simp)),
    compensatedHessianJump_chart hM hc hPatch hx hg hf hξ hGTrace hFTrace hG hF hMult,
    real_inner_smul_right,compensatedCharge_chart hM hPatch hx hGs hFs hξ hMult]

end YauGap.Rotation
