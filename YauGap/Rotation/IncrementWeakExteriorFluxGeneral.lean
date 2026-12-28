module
public import YauGap.Rotation.IncrementWeakBoundaryGeneral
public import YauGap.Rotation.IncrementWeakCompensatedExterior

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem increment_compensated_flux_wedge_general (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {g f:Bool→V→ℝ}
    (hg:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (g s) q)
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {ag af G F ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ)
    (hGs:ContDiff ℝ ∞ G)(hFs:ContDiff ℝ ∞ F)
    (hGTrace:∀s,EqOn (g s) ag M)(hFTrace:∀s,EqOn (f s) af M)
    (hG:EqOn G (sphereTraceCharge M c g) M)(hF:EqOn F (sphereTraceCharge M c f) M)
    {N:V→V}(hN:ContDiff ℝ ∞ N)(hNTrace:EqOn N (outwardSphereNormal M c) M)
    {q:V}(hq:q∈M)(e u v:V)(hu:⟪u,q⟫_ℝ=0)(hv:⟪v,q⟫_ℝ=0):
    let J:=compensatedHessianJump g f ξ q e
    let ν:=outwardSphereNormal M c q
    let D:=surfaceGradient M G q-ξ q • surfaceGradient M F q
    let δ:=G q-ξ q*F q
    let L:=fun w=>⟪e,sphereTangentProjection q (fderiv ℝ N q (surfaceTangent M q w))⟫_ℝ
    ⟪J,u⟫_ℝ*⟪v,ν⟫_ℝ-⟪J,v⟫_ℝ*⟪u,ν⟫_ℝ=
      ⟪e,ν⟫_ℝ*(⟪D,u⟫_ℝ*⟪v,ν⟫_ℝ-⟪D,v⟫_ℝ*⟪u,ν⟫_ℝ)+δ*(L u*⟪v,ν⟫_ℝ-L v*⟪u,ν⟫_ℝ):=by
  obtain ⟨U,X,hPatch,x,hx,rfl⟩:=hM.2.2.2.1 q hq
  let ν:=outwardSphereNormal M c (X x)
  let D:=surfaceGradient M G (X x)-ξ (X x) • surfaceGradient M F (X x)
  let J:=compensatedHessianJump g f ξ (X x) e
  let δ:=G (X x)-ξ (X x)*F (X x)
  let L:=fun w:V=>⟪e,sphereTangentProjection (X x) (fderiv ℝ N (X x) (surfaceTangent M (X x) w))⟫_ℝ
  have hν:=outwardSphereNormal_spec hM hc hq
  have hνn:‖ν‖=1:=hν.1
  have hνm:ν∈sphericalNormalSpace X x:=(normalComponents_at_chart hPatch hx ν).mp ⟨hν.2.1,hν.2.2.1⟩
  have hXd: DifferentiableAt ℝ X x:=(hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)).differentiableAt (by simp)
  have hU:∀ᶠ y in 𝓝 x,y∈U:=hPatch.1.mem_nhds hx
  have hs:∀ᶠ y in 𝓝 x,‖X y‖=1:=hU.mono
    (fun y hy=>hM.2.2.1 _ (Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩))
  have hDec(w:V)(hw:⟪w,X x⟫_ℝ=0):w=tangentProjection X x w+⟪ν,w⟫_ℝ • ν:=
    sphereTangent_decompose hXd hs (hPatch.2.2.1 x hx) hνn hνm hw
  have hD:D∈LinearMap.range (fderiv ℝ X x).toLinearMap:=by
    unfold D surfaceGradient
    rw [surfaceTangent_eq_chart hPatch hx]
    apply Submodule.sub_mem
    · exact Submodule.starProjection_apply_mem _ _
    · exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  have hDν:⟪D,ν⟫_ℝ=0:=(real_inner_comm ν D).trans ((Submodule.mem_orthogonal' _ _).mp hνm.1 _ hD)
  have hRow(w:V):⟪J,tangentProjection X x w⟫_ℝ=⟪D,tangentProjection X x w⟫_ℝ*⟪e,ν⟫_ℝ+δ*L w:=by
    obtain ⟨z,hz⟩ : tangentProjection X x w∈LinearMap.range (fderiv ℝ X x).toLinearMap :=
      Submodule.starProjection_apply_mem _ _
    change fderiv ℝ X x z=tangentProjection X x w at hz
    have hcl(s:Bool):X x∈closure (region M c s):=by rw [hc.region_closure hM s]; exact Or.inr hq
    have hSym:=compensatedHessianJump_symmetric (hM.2.2.1 _ hq)
        (fun s=>(hg s _ (hcl s)).of_le (by simp)) (fun s=>(hf s _ (hcl s)).of_le (by simp)) ξ e (fderiv ℝ X x z)
    have hJ:=compensatedHessianJump_chart_general hM hc hPatch hx hg hf hξ hGTrace hFTrace hG hF hGs hFs hN hNTrace z
    have hD:⟪D,fderiv ℝ X x z⟫_ℝ=fderiv ℝ G (X x) (fderiv ℝ X x z)-ξ (X x)*fderiv ℝ F (X x) (fderiv ℝ X x z):=by
      unfold D
      rw [inner_sub_left,real_inner_smul_left,inner_surfaceGradient_chartDiff hPatch hx (hGs.differentiable (by simp) _) z,
        inner_surfaceGradient_chartDiff hPatch hx (hFs.differentiable (by simp) _) z,
        fderiv_comp x (hGs.differentiable (by simp) (X x)) hXd,
        fderiv_comp x (hFs.differentiable (by simp) (X x)) hXd]
      rfl
    rw [←hz,hD]
    change ⟪compensatedHessianJump g f ξ (X x) e,fderiv ℝ X x z⟫_ℝ =_
    rw [real_inner_comm (fderiv ℝ X x z) (compensatedHessianJump g f ξ (X x) e),←hSym]
    rw [hJ,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    unfold L
    rw [surfaceTangent_eq_chart hPatch hx]
    change _=_+δ*⟪e,sphereTangentProjection (X x) (fderiv ℝ N (X x) (tangentProjection X x w))⟫_ℝ
    rw [hz]
  have hFull(w:V)(hw:⟪w,X x⟫_ℝ=0):⟪J,w⟫_ℝ=⟪D,w⟫_ℝ*⟪e,ν⟫_ℝ+δ*L w+⟪ν,w⟫_ℝ*⟪J,ν⟫_ℝ:=by
    nth_rw 1 [hDec w hw]
    rw [inner_add_right,real_inner_smul_right,hRow]
    have hDproj:⟪D,tangentProjection X x w⟫_ℝ=⟪D,w⟫_ℝ:=by
      conv_rhs => rw [hDec w hw,inner_add_right,real_inner_smul_right,hDν,mul_zero,add_zero]
    rw [hDproj]
  change ⟪J,u⟫_ℝ*⟪v,ν⟫_ℝ-⟪J,v⟫_ℝ*⟪u,ν⟫_ℝ=_
  rw [hFull u hu,hFull v hv,real_inner_comm u ν,real_inner_comm v ν]
  ring

end YauGap.Rotation
