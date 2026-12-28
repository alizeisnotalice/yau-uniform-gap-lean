module
public import YauGap.Limit.RootPoissonTorsionChamber
public import YauGap.Limit.ActualPoissonSmoothChargeApprox

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic
namespace YauGap.Limit

variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}

theorem rootPoisson_charge_mass (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hr:∀s q,fderiv ℝ (f s) q q=0)
    (hL:∀s q,q∈region M c s→Laplacian.laplacian (f s) q=1)
    {b:LocalAmbient n→ℝ}(hb:EqOn b (sphereTraceCharge M c f) M):
    (∫q,b q ∂surfaceMeasure M)=(sphereVolume n).real univ:=by
  let B:=sphereProjectedGradient ∘ f
  have hB(s:Bool)(q:LocalAmbient n)(hq:q∈closure (region M c s)):ContDiffAt ℝ ∞ (B s) q :=
    contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s q hq)
  have H:=integral_sphereRegions_stokes hM hc hB (fun _ _ h=>inner_sphereProjectedGradient_position h)
    (g:=fun _=> (1:ℝ)) contDiff_const
  have hConst : fderiv ℝ (fun _ : LocalAmbient n => (1:ℝ))=0 := by
    funext q
    exact (hasFDerivAt_const (𝕜 := ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at H
  have hD:EqOn (glueSphereRegions M c (sphereDivergence ∘ B)) (fun _=>1) (sphere 0 1\M):=by
    intro q hq
    have hq1:‖q‖=1:=by simpa only [mem_sphere,dist_zero_right] using hq.1
    have hq':q∈region M c false∪region M c true:=by rwa [region_union]
    have hSide(s:Bool)(hs:q∈region M c s):glueSphereRegions M c (sphereDivergence ∘ B) q=1:=by
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ B) s hs]
      change sphereDivergence (sphereProjectedGradient (f s)) q=1
      rw [sphereDivergence_sphereProjectedGradient_of_radial hq1 ((hf s q (subset_closure hs)).of_le (by simp))
        (Eventually.of_forall (hr s)),hL s q hs]
    exact hq'.elim (hSide false) (hSide true)
  have hJump:EqOn (sphereRegionJump M c B) b M:=by
    intro q hq
    have ho:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (outwardSphereNormal_spec hM hc hq).2.2.1
    change ⟪roundGradient (f false) q-roundGradient (f true) q,outwardSphereNormal M c q⟫_ℝ=b q
    rw [inner_sub_left,inner_roundGradient_of_tangent _ ho,inner_roundGradient_of_tangent _ ho,
      hb hq,sphereTraceCharge,map_neg,sub_eq_add_neg]
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hD,
    setIntegral_congr_fun hM.1.measurableSet hJump,
    restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H
  rw [surfaceMeasure,←H]
  simp

/-- True smooth zero-boundary Poisson potential on both actual complementary
chambers with unit interior Laplacian and the resulting exact surface charge mass. -/
theorem rootPoisson_reference (hM:Hypersurface M)(hc:GlobalSides (wall M) c):
    ∃ R:ActualSmoothPoissonCharge M c 1,
      (∫q,R.b q ∂surfaceMeasure M)=(sphereVolume n).real univ:=by
  choose F hF hL hTr using rootTorsionChamber_zero_boundary hM hc
  let f:=radialExtension ∘ F
  have hf(s:Bool)(q:LocalAmbient n)(hq:q∈closure (region M c s)):ContDiffAt ℝ ∞ (f s) q:=by
    have hq1:‖q‖=1:=by
      simpa only [mem_sphere,dist_zero_right] using closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    have hq0:q≠0:=by intro h; simp [h] at hq1
    exact contDiffAt_radialExtension hq0 (hF s).contDiffAt
  have hRad(s:Bool)(q:LocalAmbient n):fderiv ℝ (f s) q q=0:=fderiv_radialExtension_self (F s) q
  obtain ⟨b,hb,hCharge⟩:=Green.exists_extension hM (sphereTraceCharge_smoothAlong hM hc hf)
  let R:ActualSmoothPoissonCharge M c 1 :=
    {f:=f,a:=fun _=>0,b:=b,ha:=contDiff_const,hb:=hb,hf:=hf,
     radial:=fun s _ _=>Eventually.of_forall (hRad s),laplace:=hL,
     trace:=hTr,charge:=hCharge}
  exact ⟨R,rootPoisson_charge_mass hM hc hf hRad hL hCharge⟩

end YauGap.Limit
