module
public import YauGap.Rotation.IncrementWeakExteriorPairing

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem increment_compensatedColumn_tangent {g f ξ:V→ℝ}{q:V}(hq:‖q‖=1)(e:V):
    ⟪q,incrementCompensatedColumn g f ξ e q⟫_ℝ=0:=by
  unfold incrementCompensatedColumn
  rw [inner_sub_right,real_inner_smul_right]
  have h(g:V→ℝ):⟪q,covariantDerivative (gradient g) q e⟫_ℝ=0:=by
    change ⟪q,sphereTangentProjection q (fderiv ℝ (radialTangentField (gradient g)) q e)⟫_ℝ=0
    rw [real_inner_comm]
    exact inner_sphereTangentProjection_position hq _
  rw [h g,h f,mul_zero,sub_zero]

def incrementExteriorBoundarySource (M:Set V)(c:Round n→Bool)(G F ξ:V→ℝ)(e:V)
    (X Y:V→V)(q:V):ℝ:=
  let D:=surfaceGradient M G q-ξ q • surfaceGradient M F q
  let ν:=outwardSphereNormal M c q
  ⟪e,ν⟫_ℝ*(⟪D,radialTangentField X q⟫_ℝ*⟪radialTangentField Y q,ν⟫_ℝ-
    ⟪D,radialTangentField Y q⟫_ℝ*⟪radialTangentField X q,ν⟫_ℝ)

theorem increment_exterior_flux_eq (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {g f:Bool→V→ℝ}
    (hg:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (g s) q)
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {ag af G F ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ)
    (hGs:ContDiff ℝ ∞ G)(hFs:ContDiff ℝ ∞ F)
    (hGTrace:∀s,EqOn (g s) ag M)(hFTrace:∀s,EqOn (f s) af M)
    (hG:EqOn G (sphereTraceCharge M c g) M)(hF:EqOn F (sphereTraceCharge M c f) M)
    (hMult:EqOn G (fun q=>ξ q*F q) M)(e:V)(X Y:V→V):
    EqOn (sphereRegionJump M c (fun s=>incrementExteriorTestField (incrementCompensatedColumn (g s) (f s) ξ e) X Y))
      (incrementExteriorBoundarySource M c G F ξ e X Y) M:=by
  intro q hq
  let H(s:Bool):V→V:=incrementCompensatedColumn (g s) (f s) ξ e
  let u:=radialTangentField X q
  let v:=radialTangentField Y q
  let ν:=outwardSphereNormal M c q
  have hq1:=hM.2.2.1 q hq
  have hH(s:Bool):radialTangentField (H s) q=H s q:=
    radialTangentField_eq _ hq1 (increment_compensatedColumn_tangent hq1 e)
  have hu:⟪u,q⟫_ℝ=0:=(real_inner_comm q u).trans (inner_radialTangentField_position X q)
  have hv:⟪v,q⟫_ℝ=0:=(real_inner_comm q v).trans (inner_radialTangentField_position Y q)
  have hJ:H false q-H true q=compensatedHessianJump g f ξ q e:=by
    unfold H incrementCompensatedColumn compensatedHessianJump
    change _=covariantDerivative (gradient (g false)) q e-covariantDerivative (gradient (g true)) q e-
      ξ q • (covariantDerivative (gradient (f false)) q e-covariantDerivative (gradient (f true)) q e)
    rw [smul_sub]
    abel
  change ⟪incrementExteriorTestField (H false) X Y q-incrementExteriorTestField (H true) X Y q,ν⟫_ℝ=_
  unfold incrementExteriorTestField
  rw [hH false,hH true]
  change ⟪⟪H false q,u⟫_ℝ • v-⟪H false q,v⟫_ℝ • u-
    (⟪H true q,u⟫_ℝ • v-⟪H true q,v⟫_ℝ • u),ν⟫_ℝ=_
  simp only [inner_sub_left,real_inner_smul_left]
  calc
    _=⟪H false q-H true q,u⟫_ℝ*⟪v,ν⟫_ℝ-⟪H false q-H true q,v⟫_ℝ*⟪u,ν⟫_ℝ:=by
      simp only [inner_sub_left]
      ring
    _=_:=by rw [hJ];exact increment_compensated_flux_wedge hM hc hg hf hξ hGs hFs hGTrace hFTrace hG hF hMult hq e u v hu hv

/-- Literal weak exterior derivative for the compensated actual Hessian
column, tested against the wedge of two smooth spherical vector fields. -/
theorem increment_exterior_pairing_actual (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {g f:Bool→V→ℝ}
    (hg:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (g s) q)
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {ag af G F ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ)
    (hGs:ContDiff ℝ ∞ G)(hFs:ContDiff ℝ ∞ F)
    (hGTrace:∀s,EqOn (g s) ag M)(hFTrace:∀s,EqOn (f s) af M)
    (hG:EqOn G (sphereTraceCharge M c g) M)(hF:EqOn F (sphereTraceCharge M c f) M)
    (hMult:EqOn G (fun q=>ξ q*F q) M)(e:V){X Y:V→V}(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y):
    let H(s:Bool):V→V:=incrementCompensatedColumn (g s) (f s) ξ e
    (∫ q in sphere 0 1\M,glueSphereRegions M c
      (fun s q=>exteriorComponent (H s) (radialTangentField X q) (radialTangentField Y q) q+
        ⟪H s q,incrementExteriorTestDiv X Y q⟫_ℝ) q ∂μHE[n+1])=
      ∫ q in M,incrementExteriorBoundarySource M c G F ξ e X Y q ∂μHE[n]:=by
  let H(s:Bool):V→V:=incrementCompensatedColumn (g s) (f s) ξ e
  have hSq(s:Bool)(q:V)(hq:q∈closure (region M c s)):‖q‖=1:=by
    simpa only [mem_sphere,dist_zero_right] using closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
  have hH(s:Bool)(q:V)(hq:q∈closure (region M c s)):ContDiffAt ℝ ∞ (H s) q:=
    (increment_column_smooth (hSq s q hq) (hg s q hq) e).sub
      (hξ.contDiffAt.smul (increment_column_smooth (hSq s q hq) (hf s q hq) e))
  have h:=increment_exterior_pairing_generic hM hc hH hX hY
  have hFlux:=increment_exterior_flux_eq hM hc hg hf hξ hGs hFs hGTrace hFTrace hG hF hMult e X Y
  rw [setIntegral_congr_fun hM.1.measurableSet hFlux] at h
  refine (setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) ?_).trans h
  intro q hq
  have hq1:‖q‖=1:=by simpa only [mem_sphere,dist_zero_right] using hq.1
  have hq':q∈region M c false∪region M c true:=by rwa [region_union]
  let E(s:Bool)(q:V):ℝ:=exteriorComponent (H s) (radialTangentField X q) (radialTangentField Y q) q+
    ⟪H s q,incrementExteriorTestDiv X Y q⟫_ℝ
  let E'(s:Bool)(q:V):ℝ:=exteriorComponent (H s) (radialTangentField X q) (radialTangentField Y q) q+
    ⟪radialTangentField (H s) q,incrementExteriorTestDiv X Y q⟫_ℝ
  change glueSphereRegions M c E q=glueSphereRegions M c E' q
  have he(s:Bool)(hs:q∈region M c s):glueSphereRegions M c E q=glueSphereRegions M c E' q := by
    rw [eqOn_glueSphereRegions E s hs,eqOn_glueSphereRegions E' s hs]
    unfold E E'
    rw [radialTangentField_eq _ hq1 (increment_compensatedColumn_tangent hq1 e)]
  exact hq'.elim (he false) (he true)

end YauGap.Rotation
