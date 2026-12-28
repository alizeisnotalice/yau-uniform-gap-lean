module
public import YauGap.Rotation.ProjectedGradientRegularRadial
public import YauGap.Limit.GluedGreenDistribution

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Harmonic Geometry Separation Hodge Limit

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- Signed scalar Green identity for a piecewise smooth function with
NON-common trace. The actual jump is retained, not discarded. -/
theorem projectedRegular_scalar_jump_green (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s))
    {φ:E (n+2)→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∫ q,glueSphereRegions M c B q * roundLaplacian φ q ∂sphereVolume n)=
      (∫ q in M,(B false q-B true q)*⟪roundGradient φ q,outwardSphereNormal M c q⟫_ℝ∂μHE[n])-
        (∫ q,⟪glueSphereRegions M c (roundGradient∘B) q,roundGradient φ q⟫_ℝ∂sphereVolume n):=by
  let W:Bool→E (n+2)→E (n+2):=fun s q=>B s q • roundGradient φ q
  have hW (s:Bool)(q:E (n+2))(hq:q∈closure (region M c s)):ContDiffAt ℝ ∞ (W s) q:=
    ((hB s).contDiffAt).smul (contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt)
  have hTan (s:Bool)(q:E (n+2))(hq:‖q‖=1):⟪q,W s q⟫_ℝ=0:=by
    have hT:⟪q,roundGradient φ q⟫_ℝ=0:=inner_sphereProjectedGradient_position hq
    simp only[W,real_inner_smul_right,hT,mul_zero]
  have hStokes:=integral_sphereRegions_stokes hM hc hW hTan (g:=fun _=>1) contDiff_const
  have hJump:(∫ q in M,(1:ℝ)*sphereRegionJump M c W q∂μHE[n])=
      ∫ q in M,(B false q-B true q)*⟪roundGradient φ q,outwardSphereNormal M c q⟫_ℝ∂μHE[n] := by
    apply setIntegral_congr_fun hM.1.measurableSet
    intro q hq
    unfold sphereRegionJump W
    change 1 * ⟪B false q • roundGradient φ q - B true q • roundGradient φ q,outwardSphereNormal M c q⟫_ℝ = _
    rw[←sub_smul,real_inner_smul_left,one_mul]
  rw[hJump] at hStokes
  have hStokes':(∫ q,glueSphereRegions M c (sphereDivergence∘W) q ∂sphereVolume n)=
      ∫ q in M,(B false q-B true q)*⟪roundGradient φ q,outwardSphereNormal M c q⟫_ℝ∂μHE[n]:=by
    rw[←sphereVolume_eq_twoSided hM]
    convert hStokes using 2
    simp[sphereDivergenceTest]
  let L (q:E (n+2)):=glueSphereRegions M c B q*roundLaplacian φ q
  let G (q:E (n+2)):=⟪glueSphereRegions M c (roundGradient∘B) q,roundGradient φ q⟫_ℝ
  have hL:Integrable L (sphereVolume n):=by
    rw[←sphereVolume_eq_twoSided hM]
    have hI:=integrableOn_glueSphereRegions (B:=fun s q=>B s q*roundLaplacian φ q)
      hM hc (fun s=>((hB s).continuous.mul
        (continuous_roundLaplacian hφ)).continuousOn)
    apply hI.congr_fun _ ((isClosed_sphere.measurableSet).diff hM.1.measurableSet)
    intro q hq
    unfold L glueSphereRegions
    by_cases h:q∈region M c false <;> simp[h]
  have hG:Integrable G (sphereVolume n):=by
    rw[←sphereVolume_eq_twoSided hM]
    have hI:=integrableOn_glueSphereRegions
      (B:=fun s q=>⟪roundGradient (B s) q,roundGradient φ q⟫_ℝ) hM hc
      (fun s q hq=>((contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt
        ).continuousAt.inner (contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
        ).continuousAt).continuousWithinAt)
    apply hI.congr_fun _ ((isClosed_sphere.measurableSet).diff hM.1.measurableSet)
    intro q hq
    unfold G glueSphereRegions
    by_cases h:q∈region M c false <;> simp[h]
  have hAE:∀ᵐ q∂sphereVolume n,q∈sphere (0:E (n+2)) 1\M:=by
    rw[←sphereVolume_eq_twoSided hM]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hDiv:glueSphereRegions M c (sphereDivergence∘W)=ᵐ[sphereVolume n] (fun q=>L q+G q):=by
    filter_upwards[hAE] with q hq
    rw[←region_union M c] at hq
    have hSide (s:Bool)(hs:q∈region M c s):
        glueSphereRegions M c (sphereDivergence∘W) q=L q+G q:=by
      have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (region_subset M c s hs).1
      have hT:⟪q,roundGradient φ q⟫_ℝ=0:=inner_sphereProjectedGradient_position hq1
      unfold L G
      rw[eqOn_glueSphereRegions (sphereDivergence∘W) s hs,eqOn_glueSphereRegions B s hs,
        eqOn_glueSphereRegions (roundGradient∘B) s hs]
      change sphereDivergence (fun y=>B s y • roundGradient φ y) q=
        B s q*roundLaplacian φ q+⟪roundGradient (B s) q,roundGradient φ q⟫_ℝ
      have hD:DifferentiableAt ℝ (roundGradient φ) q:=
        (contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt).differentiableAt (by simp)
      rw[sphereDivergence_smul hD ((hB s).differentiable (by simp) q) ((real_inner_comm _ _).trans hT),
        ←inner_roundGradient_of_tangent _ hT]
      rfl
    exact hq.elim (hSide false) (hSide true)
  rw[integral_congr_ae hDiv,integral_add hL hG] at hStokes'
  change (∫ q,L q∂sphereVolume n)=(∫ q in M,(B false q-B true q)*⟪roundGradient φ q,outwardSphereNormal M c q⟫_ℝ∂μHE[n])-(∫ q,G q∂sphereVolume n)
  linarith

end YauGap.Rotation
