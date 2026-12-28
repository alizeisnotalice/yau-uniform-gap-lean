module
public import YauGap.Rotation.ExponentialPoissonScalarWeak
public import YauGap.Hodge.Green

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "vol" => YauGap.Harmonic.sphereVolume n

/-- True weak first derivative of a common-trace chamber scalar.
No singular first derivative remains across the hypersurface. -/
theorem normalized_poisson_scalar_gradient {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a:V→ℝ}(hTrace:∀s,EqOn (f s) a M)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y)(hYt:∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0):
    (∫x:S,poissonScalarField M c f x*sphereDivergence (radialTangentField Y) x∂ρ)+
      ∫x:S,⟪poissonVectorField M c f x,Y x⟫_ℝ∂ρ=0:=by
  let R:=radialTangentField Y
  let B(s:Bool)(q:V):V:=f s q • R q
  have hR(q:V)(hq:‖q‖=1):ContDiffAt ℝ ∞ R q:=by
    have hq0:q≠0:=by intro h; simp [h] at hq
    exact contDiffAt_radialTangentField hq0 hY.contDiffAt
  have hB(s:Bool)(q:V)(hq:q∈closure (YauGap.Separation.region M c s)):ContDiffAt ℝ ∞ (B s) q:=by
    have hqS:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    exact (hf s q hq).smul (hR q (mem_sphere_zero_iff_norm.mp hqS))
  have hBt(s:Bool)(q:V)(hq:‖q‖=1):⟪q,B s q⟫_ℝ=0:=by
    unfold B R
    rw [real_inner_smul_right,inner_radialTangentField_position,mul_zero]
  have hSt:=integral_sphereRegions_stokes hM hc hB hBt (g:=fun _=>1) contDiff_const
  have hConst:fderiv ℝ (fun _ : V=>(1:ℝ))=0:=funext fun q=>(hasFDerivAt_const (𝕜:=ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at hSt
  have hFlux:EqOn (sphereRegionJump M c B) (fun _=>0) M:=by
    intro q hq
    unfold sphereRegionJump B
    rw [hTrace false hq,hTrace true hq,sub_self,inner_zero_left]
  let F(q:V):ℝ:=glueSphereRegions M c f q*sphereDivergence R q
  let P(q:V):ℝ:=⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,Y q⟫_ℝ
  have hBd(s:Bool)(q:V)(hq:q∈YauGap.Separation.region M c s):glueSphereRegions M c (sphereDivergence∘B) q=F q+P q:=by
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (YauGap.Separation.region_subset M c s hq).1
    have hRs:⟪R q,q⟫_ℝ=0:=(real_inner_comm _ _).trans (inner_radialTangentField_position Y q)
    unfold F P
    rw [eqOn_glueSphereRegions (sphereDivergence∘B) s hq,eqOn_glueSphereRegions f s hq,
      eqOn_glueSphereRegions (fun s=>radialTangentField (gradient (f s))) s hq]
    change sphereDivergence (fun y=>f s y • R y) q=f s q*sphereDivergence R q+
      ⟪radialTangentField (gradient (f s)) q,Y q⟫_ℝ
    rw [sphereDivergence_smul ((hR q hq1).differentiableAt (by simp)) ((hf s q (subset_closure hq)).differentiableAt (by simp)) hRs]
    have hYeq:R q=Y q:=radialTangentField_of_tangent_on_sphere hq1 (hYt q hq1)
    rw [hYeq,radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq1,←inner_gradient_left]
    change _=f s q*sphereDivergence R q+⟪roundGradient (f s) q,Y q⟫_ℝ
    rw [inner_roundGradient_of_tangent (f s) (hYt q hq1),inner_gradient_left]
  have hBulk:EqOn (glueSphereRegions M c (sphereDivergence∘B)) (fun q=>F q+P q) (sphere 0 1\M):=by
    intro q hq
    have hq':q∈YauGap.Separation.region M c false∪YauGap.Separation.region M c true:=by rwa [YauGap.Separation.region_union]
    exact hq'.elim (hBd false q) (hBd true q)
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hBulk,
    setIntegral_congr_fun hM.1.measurableSet hFlux,integral_zero,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at hSt
  have hFc(s:Bool):ContinuousOn (fun q=>f s q*sphereDivergence R q) (closure (YauGap.Separation.region M c s)):=by
    intro q hq
    have hqS:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    exact ((hf s q hq).continuousAt.mul (continuousAt_sphereDivergence_of_contDiffAt ((hR q (mem_sphere_zero_iff_norm.mp hqS)).of_le (by simp)))).continuousWithinAt
  have hPc(s:Bool):ContinuousOn (fun q=>⟪radialTangentField (gradient (f s)) q,Y q⟫_ℝ)
      (closure (YauGap.Separation.region M c s)):=by
    intro q hq
    have hqS:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hqS
    have hq0:q≠0:=by intro h; simp [h] at hq1
    have H:ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q:=by
      apply contDiffAt_radialTangentField hq0
      rw [radialRetraction_eq_self_of_norm_eq_one hq1]
      exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
    exact (H.continuousAt.inner hY.continuous.continuousAt).continuousWithinAt
  have hFi:Integrable F vol:=by
    have H:=integrableOn_glueSphereRegions hM hc hFc
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H
    exact H.congr (ae_of_all _ fun q=>by unfold F glueSphereRegions Set.piecewise;split <;> rfl)
  have hPi:Integrable P vol:=by
    have H:=integrableOn_glueSphereRegions hM hc hPc
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H
    exact H.congr (ae_of_all _ fun q=>by unfold P glueSphereRegions Set.piecewise;split <;> rfl)
  change (∫q,F q+P q∂vol)=0 at hSt
  rw [integral_add hFi hPi] at hSt
  change (∫x:S,F x∂ρ)+(∫x:S,P x∂ρ)=0
  rw [integral_sphericalProbability_ambient_ae F hFi.aestronglyMeasurable,
    integral_sphericalProbability_ambient_ae P hPi.aestronglyMeasurable,←mul_add,hSt,mul_zero]

end YauGap.Rotation
