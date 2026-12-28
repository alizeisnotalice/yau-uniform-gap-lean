module
public import YauGap.Rotation.IncrementWeakExteriorStokes
public import YauGap.Rotation.IncrementWeakExteriorFlux

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem increment_exterior_pairing_generic (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {H:Bool→V→V}
    (hH:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (H s) q)
    {X Y:V→V}(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y):
    (∫ q in sphere 0 1\M,glueSphereRegions M c
      (fun s q=>exteriorComponent (H s) (radialTangentField X q) (radialTangentField Y q) q+
        ⟪radialTangentField (H s) q,incrementExteriorTestDiv X Y q⟫_ℝ) q ∂μHE[n+1])=
      ∫ q in M, sphereRegionJump M c (fun s=>incrementExteriorTestField (H s) X Y) q ∂μHE[n]:=by
  let B:=fun s=>incrementExteriorTestField (H s) X Y
  have hSq(s:Bool)(q:V)(hq:q∈closure (region M c s)):‖q‖=1:=by
    simpa only [mem_sphere,dist_zero_right] using closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
  have hB(s:Bool)(q:V)(hq:q∈closure (region M c s)):ContDiffAt ℝ ∞ (B s) q:=by
    have hq1:=hSq s q hq
    have hq0:q≠0:=by intro h; simp [h] at hq1
    have hR:ContDiffAt ℝ ∞ (radialTangentField (H s)) q:=by
      apply contDiffAt_radialTangentField hq0
      rw [radialRetraction_eq_self_of_norm_eq_one hq1]
      exact hH s q hq
    have hXr:=contDiffAt_radialTangentField hq0 hX.contDiffAt
    have hYr:=contDiffAt_radialTangentField hq0 hY.contDiffAt
    exact ((hR.inner ℝ hXr).smul hYr).sub ((hR.inner ℝ hYr).smul hXr)
  have hBt(s:Bool)(q:V)(_hq:‖q‖=1):⟪q,B s q⟫_ℝ=0:=by
    simp [B,incrementExteriorTestField,inner_sub_right,real_inner_smul_right,inner_radialTangentField_position]
  have hSt:=integral_sphereRegions_stokes hM hc hB hBt (g:=fun _=> (1:ℝ)) contDiff_const
  have hConst : fderiv ℝ (fun _ : V => (1:ℝ))=0 := by
    funext q
    exact (hasFDerivAt_const (𝕜 := ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at hSt
  let E(s:Bool)(q:V):ℝ:=exteriorComponent (H s) (radialTangentField X q) (radialTangentField Y q) q+
    ⟪radialTangentField (H s) q,incrementExteriorTestDiv X Y q⟫_ℝ
  have hBulk:EqOn (glueSphereRegions M c (sphereDivergence ∘ B)) (glueSphereRegions M c E) (sphere 0 1\M):=by
    intro q hq
    have hq':q∈region M c false∪region M c true:=by rwa [region_union]
    have hSide(s:Bool)(hs:q∈region M c s):glueSphereRegions M c (sphereDivergence ∘ B) q=
        glueSphereRegions M c E q:=by
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ B) s hs,eqOn_glueSphereRegions E s hs]
      exact increment_exteriorTestField_div (hSq s q (subset_closure hs)) (hH s q (subset_closure hs))
        hX.contDiffAt hY.contDiffAt
    exact hq'.elim (hSide false) (hSide true)
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hBulk] at hSt
  exact hSt

end YauGap.Rotation
