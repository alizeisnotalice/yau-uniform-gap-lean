module
public import YauGap.Rotation.IncrementWeakExteriorError
public import YauGap.Limit.ActualPoissonCanonicalTensorWeak

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

def incrementWedgeTest (τ:V→ℝ)(X Y:V→V)(q:V):V:=
  ⟪roundGradient τ q,radialTangentField Y q⟫_ℝ • radialTangentField X q-
  ⟪roundGradient τ q,radialTangentField X q⟫_ℝ • radialTangentField Y q

theorem increment_wedgeTest_pair (τ:V→ℝ)(W X Y:V→V)(q:V):
    tangentialJumpWedge τ W (radialTangentField X q) (radialTangentField Y q) q=
      ⟪radialTangentField W q,incrementWedgeTest τ X Y q⟫_ℝ:=by
  unfold tangentialJumpWedge incrementWedgeTest
  simp only [inner_sub_right,real_inner_smul_right]
  rw [real_inner_comm (radialTangentField W q) (radialTangentField X q),
    real_inner_comm (radialTangentField W q) (radialTangentField Y q)]
  ring

def incrementSurfaceWedgeTest (M:Set V)(c:Round n→Bool)(e:V)(X Y:V→V)(q:V):V:=
  let ν:=outwardSphereNormal M c q
  ⟪e,ν⟫_ℝ • (⟪radialTangentField Y q,ν⟫_ℝ • radialTangentField X q-
    ⟪radialTangentField X q,ν⟫_ℝ • radialTangentField Y q)

theorem increment_surfaceWedgeTest_pair (M:Set V)(c:Round n→Bool)(G F ξ:V→ℝ)(e:V)(X Y:V→V)(q:V):
    incrementExteriorBoundarySource M c G F ξ e X Y q=
      ⟪surfaceGradient M G q,incrementSurfaceWedgeTest M c e X Y q⟫_ℝ-
      ⟪surfaceGradient M F q,ξ q • incrementSurfaceWedgeTest M c e X Y q⟫_ℝ:=by
  unfold incrementExteriorBoundarySource incrementSurfaceWedgeTest
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem increment_radial_continuousOn {W:V→V}(hW:ContDiff ℝ ∞ W):
    ContinuousOn (radialTangentField W) (sphere 0 1):=by
  intro q hq
  have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq
  have hq0:q≠0:=by intro h; simp [h] at hq1
  exact (contDiffAt_radialTangentField hq0 hW.contDiffAt).continuousAt.continuousWithinAt

theorem increment_wedgeTest_continuousOn {τ:V→ℝ}{X Y:V→V}(hτ:ContDiff ℝ ∞ τ)
    (hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y):
    ContinuousOn (incrementWedgeTest τ X Y) (sphere 0 1):=by
  have hG:Continuous (roundGradient τ):=(contDiff_iff_contDiffAt.mpr
    (fun q=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hτ.contDiffAt))).continuous
  have h1:ContinuousOn (fun q=>⟪roundGradient τ q,radialTangentField Y q⟫_ℝ) (sphere 0 1):=
    hG.continuousOn.inner (increment_radial_continuousOn hY)
  have h2:ContinuousOn (fun q=>⟪roundGradient τ q,radialTangentField X q⟫_ℝ) (sphere 0 1):=
    hG.continuousOn.inner (increment_radial_continuousOn hX)
  exact (h1.smul (increment_radial_continuousOn hX)).sub (h2.smul (increment_radial_continuousOn hY))

theorem increment_testDiv_continuousOn {X Y:V→V}(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y):
    ContinuousOn (incrementExteriorTestDiv X Y) (sphere 0 1):=by
  intro q hq
  have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq
  have hq0:q≠0:=by intro h; simp [h] at hq1
  have hA:ContDiffAt ℝ ∞ (radialTangentField X) q:=contDiffAt_radialTangentField hq0 hX.contDiffAt
  have hB:ContDiffAt ℝ ∞ (radialTangentField Y) q:=contDiffAt_radialTangentField hq0 hY.contDiffAt
  have hAB:ContDiffAt ℝ ∞ (fun y=>fderiv ℝ (radialTangentField X) y (radialTangentField Y y)) q:=
    (hA.fderiv_right (by simp)).clm_apply hB
  have hBA:ContDiffAt ℝ ∞ (fun y=>fderiv ℝ (radialTangentField Y) y (radialTangentField X y)) q:=
    (hB.fderiv_right (by simp)).clm_apply hA
  have hDX:ContDiffAt ℝ ∞ (fun y=>covariantDerivative X y (radialTangentField Y y)) q:=by
    change ContDiffAt ℝ ∞ (fun y=>_ - ⟪y,fderiv ℝ (radialTangentField X) y (radialTangentField Y y)⟫_ℝ • y) q
    exact hAB.sub ((contDiffAt_id.inner ℝ hAB).smul contDiffAt_id)
  have hDY:ContDiffAt ℝ ∞ (fun y=>covariantDerivative Y y (radialTangentField X y)) q:=by
    change ContDiffAt ℝ ∞ (fun y=>_ - ⟪y,fderiv ℝ (radialTangentField Y) y (radialTangentField X y)⟫_ℝ • y) q
    exact hBA.sub ((contDiffAt_id.inner ℝ hBA).smul contDiffAt_id)
  exact (((hDX.continuousAt.sub hDY.continuousAt).add
    ((continuousAt_sphereDivergence_of_contDiffAt (hB.of_le (by simp))).smul hA.continuousAt)).sub
    ((continuousAt_sphereDivergence_of_contDiffAt (hA.of_le (by simp))).smul hB.continuousAt)).continuousWithinAt

theorem increment_surfaceWedgeTest_continuousOn (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {X Y:V→V}(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    ContinuousOn (incrementSurfaceWedgeTest M c e X Y) M:=by
  have hMS:M⊆sphere 0 1:=fun q hq=>mem_sphere_zero_iff_norm.mpr (hM.2.2.1 _ hq)
  have hN:=continuousOn_outwardSphereNormal hM hc
  have hA:=(increment_radial_continuousOn hX).mono hMS
  have hB:=(increment_radial_continuousOn hY).mono hMS
  have hE:ContinuousOn (fun q=>⟪e,outwardSphereNormal M c q⟫_ℝ) M:=continuousOn_const.inner hN
  have h1:ContinuousOn (fun q=>⟪radialTangentField Y q,outwardSphereNormal M c q⟫_ℝ) M:=hB.inner hN
  have h2:ContinuousOn (fun q=>⟪radialTangentField X q,outwardSphereNormal M c q⟫_ℝ) M:=hA.inner hN
  exact hE.smul ((h1.smul hA).sub (h2.smul hB))

end YauGap.Rotation
