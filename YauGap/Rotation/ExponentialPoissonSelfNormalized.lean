module
public import YauGap.Rotation.ExponentialPoissonChargeMass
public import YauGap.Hodge.PoissonSelfEnergy

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "vol" => YauGap.Harmonic.sphereVolume n
local notation "W" => Measure.real (roundVolume n) univ

theorem true_chamber_surface_pair {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a b:V→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)(hTrace:∀s,EqOn (f s) a M)
    {x:S}(hx:(x:V)∈M):
    ⟪physicalSurfaceGradient M b x,poissonVectorField M c f x⟫_ℝ=
      ⟪surfaceGradient M a x,surfaceGradient M b x⟫_ℝ:=by
  classical
  have hxN:(x:V)∉YauGap.Separation.region M c false:=fun h=>((YauGap.Separation.region_subset M c false) h).2 hx
  have hxtrue:(x:V)∈closure (YauGap.Separation.region M c true):=by
    rw [hc.region_closure hM true]
    exact Or.inr hx
  obtain ⟨U,X,hX,u,hu,he⟩:=hM.2.2.2.1 x hx
  have hz:‖(x:V)‖=1:=hM.2.2.1 x hx
  rw [physicalSurfaceGradient,if_pos hx,poissonVectorField,glueSphereRegions,piecewise_eq_of_notMem _ _ _ hxN,
    radialTangentField,radialRetraction_eq_self_of_norm_eq_one hz,roundProjection]
  have hJ:=physicalSurfaceGradient_tangent hM hb x
  rw [physicalSurfaceGradient,if_pos hx] at hJ
  have hJ':⟪surfaceGradient M b x,(x:V)⟫_ℝ=0:=(real_inner_comm _ _).trans hJ
  rw [inner_sub_right,real_inner_smul_right,hJ',mul_zero,sub_zero]
  rw [←he,←YauGap.Green.push_gradCoeffs hX hu (hb.differentiable (by simp) _)]
  have hTraceEv:(f true ∘ X)=ᶠ[𝓝 u](a ∘ X):=by
    filter_upwards [hX.1.mem_nhds hu] with y hy
    exact hTrace true (YauGap.Area.patch_image_subset hX Subset.rfl (mem_image_of_mem _ hy))
  let v:=YauGap.Green.gradCoeffs X b u
  have hDf:DifferentiableAt ℝ (f true) (X u):=(hf true _ (he.symm ▸ hxtrue)).differentiableAt (by simp)
  have hDX:DifferentiableAt ℝ X u:=(hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp)
  rw [inner_gradient_right,inner_surfaceGradient_chartDiff hX hu (ha.differentiable (by simp) _) v,
    ←hTraceEv.fderiv_eq,fderiv_comp u hDf hDX]
  rfl

/-- Actual normalized version of the exact physical Poisson self-energy. -/
theorem normalized_poisson_self_energy {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a b:V→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M):
    (∫x:S,‖covariantCoordinates (poissonTensorField M c f x)‖^2∂ρ)+
      (n:ℝ)*(∫x:S,‖poissonVectorField M c f x‖^2∂ρ)=
      d^2+2*(∫x:S,⟪physicalSurfaceGradient M b x,poissonVectorField M c f x⟫_ℝ∂sphericalSurfaceMeasure M):=by
  let T(q:V):ℝ:=‖covariantCoordinates (glueSphereRegions M c (fun s=>covariantDerivative (gradient (f s))) q)‖^2
  let p(q:V):ℝ:=‖glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q‖^2
  let J(q:V):ℝ:=⟪surfaceGradient M a q,surfaceGradient M b q⟫_ℝ
  have hcont(s:Bool)(q:V)(hq:q∈closure (YauGap.Separation.region M c s)):
      ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q:=by
    have hqS:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hqS
    have hq0:q≠0:=by intro h; simp [h] at hq1
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq1]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
  have hTc(s:Bool):ContinuousOn (fun q=>‖covariantCoordinates (covariantDerivative (gradient (f s)) q)‖^2)
      (closure (YauGap.Separation.region M c s)):=by
    intro q hq
    have hC:ContinuousAt (covariantDerivative (gradient (f s))) q:=sphereTangentProjection_smooth.continuous.continuousAt.mul
      ((hcont s q hq).continuousAt_fderiv (by simp))
    exact ((covariantCoordinates_continuous.continuousAt.comp hC).norm.pow 2).continuousWithinAt
  have hpc(s:Bool):ContinuousOn (fun q=>‖radialTangentField (gradient (f s)) q‖^2)
      (closure (YauGap.Separation.region M c s)):=fun q hq=>((hcont s q hq).continuousAt.norm.pow 2).continuousWithinAt
  have hTi:Integrable T vol:=by
    have h:=integrableOn_glueSphereRegions hM hc hTc
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at h
    exact h.congr (ae_of_all _ fun q=>by unfold T glueSphereRegions Set.piecewise;split <;> rfl)
  have hpi:Integrable p vol:=by
    have h:=integrableOn_glueSphereRegions hM hc hpc
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at h
    exact h.congr (ae_of_all _ fun q=>by unfold p glueSphereRegions Set.piecewise;split <;> rfl)
  have hJi:Integrable J (surfaceMeasure M):=integrable_surfaceGradient_inner hM (ha.of_le (by simp)) (hb.of_le (by simp))
  have hW:=poisson_self_energy_covariant hM hc ha hb hf hE hL hTrace hCharge
  dsimp only at hW
  have hT_eq:(∫q,‖glueSphereRegions M c (fun s q=>covariantCoordinates (covariantDerivative (gradient (f s)) q)) q‖^2∂vol)=∫q,T q∂vol:=by
    apply integral_congr_ae
    exact ae_of_all _ fun q=>by
      dsimp only
      unfold T glueSphereRegions Set.piecewise
      split <;> rfl
  rw [hT_eq] at hW
  change (∫q,T q∂vol)+(n:ℝ)*(∫q,p q∂vol)=d^2*(Measure.real vol univ)+2*(∫q,J q∂surfaceMeasure M) at hW
  have hJ_eq:(∫x:S,⟪physicalSurfaceGradient M b x,poissonVectorField M c f x⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫x:S,J x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    exact (sphericalSurfaceMeasure_ae hM).mono fun x hx=>true_chamber_surface_pair hM hc hf ha hb hTrace hx
  rw [hJ_eq]
  change (∫x:S,T x∂ρ)+(n:ℝ)*(∫x:S,p x∂ρ)=d^2+2*(∫x:S,J x∂sphericalSurfaceMeasure M)
  rw [integral_sphericalProbability_ambient_ae T hTi.aestronglyMeasurable,
    integral_sphericalProbability_ambient_ae p hpi.aestronglyMeasurable,integral_sphericalSurfaceMeasure_ae hM J hJi.aestronglyMeasurable]
  have hmass:Measure.real vol univ=W:=by
    rw [←map_roundVolume n]
    simp [Measure.real,Measure.map_apply measurable_subtypeVal]
  rw [hmass] at hW
  have hw0:W≠0:=(roundVolume_mass_pos n).ne'
  calc
    _=W⁻¹*((∫q,T q∂vol)+(n:ℝ)*(∫q,p q∂vol)):=by ring
    _=_:=by rw [hW];field_simp

end YauGap.Rotation
