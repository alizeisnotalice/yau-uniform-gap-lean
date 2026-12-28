module
public import YauGap.Rotation.ExponentialPhysicalMeasure
public import YauGap.Rotation.ExponentialSmoothSection
public import YauGap.Hodge.PoissonLoadTrace

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "B" => V→L[ℝ]V

def poissonVectorField (M:Set V)(c:YauGap.Separation.Round n→Bool)(f:Bool→V→ℝ)(x:S):V:=
  glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) x

def poissonTensorField (M:Set V)(c:YauGap.Separation.Round n→Bool)(f:Bool→V→ℝ)(x:S):B:=
  glueSphereRegions M c (fun s=>covariantDerivative (gradient (f s))) x

theorem physical_poisson_chamber_bounds {M:Set (LocalAmbient n)} {c:YauGap.Separation.Round n→Bool} (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀ s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q):
    Measurable (poissonVectorField M c f) ∧ Measurable (poissonTensorField M c f) ∧
      ∃ A:ℝ,0≤A∧∀x:S,‖poissonVectorField M c f x‖≤A∧‖poissonTensorField M c f x‖≤A:=by
  let P(z:V):B:=sphereTangentProjection z
  have hR:Continuous (fun z:V=>InnerProductSpace.rankOne ℝ z z):=by
    let L:V→L[ℝ](V→L[ℝ] B):=InnerProductSpace.rankOne ℝ
    exact L.continuous.clm_apply continuous_id
  have hP:Continuous P:=continuous_const.sub hR
  have hC(s:Bool)(q:V)(hq:q∈closure (YauGap.Separation.region M c s)):
      ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q:=by
    have hSq:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hSq
    have hq0:q≠0:=by intro h; simp [h] at hq1
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq1]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
  have hF₁(s:Bool):ContinuousOn (radialTangentField (gradient (f s))) (closure (YauGap.Separation.region M c s)):=
    fun q hq=>(hC s q hq).continuousAt.continuousWithinAt
  have hF₂(s:Bool):ContinuousOn (covariantDerivative (gradient (f s))) (closure (YauGap.Separation.region M c s)):=by
    intro q hq
    have hD:ContinuousAt (fderiv ℝ (radialTangentField (gradient (f s)))) q:=(hC s q hq).continuousAt_fderiv (by simp)
    have hPq:ContinuousAt P q:=hP.continuousAt
    change ContinuousWithinAt (fun q=>P q*fderiv ℝ (radialTangentField (gradient (f s))) q) _ q
    exact (hPq.mul hD).continuousWithinAt
  obtain ⟨hp,A,hA,hpB⟩:=gluedSphere_measurable_bounded hM hc hF₁
  obtain ⟨hT,C,hC0,hTB⟩:=gluedSphere_measurable_bounded hM hc hF₂
  exact ⟨hp,hT,max A C,hA.trans (le_max_left _ _),
    fun x=>⟨(hpB x).trans (le_max_left _ _),(hTB x).trans (le_max_right _ _)⟩⟩

theorem poissonVectorField_tangent {M:Set (LocalAmbient n)} {c:YauGap.Separation.Round n→Bool} (f:Bool→V→ℝ)(x:S):
    ⟪(x:V),poissonVectorField M c f x⟫_ℝ=0:=by
  unfold poissonVectorField glueSphereRegions Set.piecewise
  split <;> exact inner_radialTangentField_position _ _

theorem poissonTensorField_radial_zero {M:Set (LocalAmbient n)} {c:YauGap.Separation.Round n→Bool} (f:Bool→V→ℝ)(x:S):
    poissonTensorField M c f x (x:V)=0:=by
  unfold poissonTensorField glueSphereRegions Set.piecewise
  split <;> exact covariantDerivative_position _ _

theorem poissonTensorField_range_tangent {M:Set (LocalAmbient n)} {c:YauGap.Separation.Round n→Bool} (f:Bool→V→ℝ)(x:S)(u:V):
    ⟪poissonTensorField M c f x u,(x:V)⟫_ℝ=0:=by
  unfold poissonTensorField glueSphereRegions Set.piecewise
  have hq:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  split <;> exact inner_sphereTangentProjection_position hq _

theorem poissonTensorField_symmetric {M:Set (LocalAmbient n)} {c:YauGap.Separation.Round n→Bool} (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀ s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (x:S)(u v:V):⟪u,poissonTensorField M c f x v⟫_ℝ=⟪v,poissonTensorField M c f x u⟫_ℝ:=by
  have hq:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  classical
  by_cases hx:(x:V)∈YauGap.Separation.region M c false
  · unfold poissonTensorField
    rw [eqOn_glueSphereRegions _ false hx]
    exact covariantDerivative_gradient_symm ((hf false _ (subset_closure hx)).of_le (by simp)) hq u v
  · have ht:(x:V)∈closure (YauGap.Separation.region M c true):=by
      by_cases hm:(x:V)∈M
      · rw [hc.region_closure hM true]
        exact Or.inr hm
      · have he:(x:V)∈sphere (0:V) 1\M:=⟨x.property,hm⟩
        rw [←YauGap.Separation.region_union M c] at he
        exact subset_closure (he.resolve_left hx)
    unfold poissonTensorField glueSphereRegions
    rw [piecewise_eq_of_notMem _ _ _ hx]
    exact covariantDerivative_gradient_symm ((hf true _ ht).of_le (by simp)) hq u v

/-- Borel unit source normals extended arbitrarily off the actual surface.
Only the original surface measure is used in the kernel pairings. -/
def physicalSurfaceNormal (M:Set V)(c:YauGap.Separation.Round n→Bool)(x:S):V:=by
  classical
  exact if (x:V)∈M then outwardSphereNormal M c x else coordinateVector 0

theorem physicalSurfaceNormal_measurable_unit {M:Set (LocalAmbient n)} {c:YauGap.Separation.Round n→Bool} (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c):
    Measurable (physicalSurfaceNormal M c) ∧ ∀x:S,‖physicalSurfaceNormal M c x‖=1:=by
  classical
  let E:Set S:=Subtype.val ⁻¹' M
  have hC:ContinuousOn (fun x:S=>outwardSphereNormal M c x) E:=
    (continuousOn_outwardSphereNormal hM hc).comp continuous_subtypeVal.continuousOn (fun _ hx=>hx)
  have hm:Measurable (E.piecewise (fun x:S=>outwardSphereNormal M c x) (fun _=>coordinateVector 0)):=
    hC.measurable_piecewise continuous_const.continuousOn (hM.1.measurableSet.preimage measurable_subtypeVal)
  refine ⟨hm,?_⟩
  intro x
  unfold physicalSurfaceNormal
  by_cases hx:(x:V)∈M
  · rw [if_pos hx]
    exact (outwardSphereNormal_spec hM hc hx).1
  · rw [if_neg hx]
    exact (EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.1 0

def physicalSurfaceGradient (M:Set V)(b:V→ℝ)(x:S):V:=by
  classical
  exact if (x:V)∈M then surfaceGradient M b x else 0

theorem physicalSurfaceGradient_measurable_bounded {M:Set (LocalAmbient n)} (hM:Hypersurface M){b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    Measurable (physicalSurfaceGradient M b) ∧
    ∃ A:ℝ,0≤A∧∀x:S,‖physicalSurfaceGradient M b x‖≤A:=by
  classical
  let E:Set S:=Subtype.val ⁻¹' M
  have hC:ContinuousOn (surfaceGradient M b) M:=continuousOn_surfaceGradient hM.2.2.2.1 (hb.of_le (by simp : (1:ℕ∞ω)≤∞))
  have hC':ContinuousOn (fun x:S=>surfaceGradient M b x) E:=hC.comp continuous_subtypeVal.continuousOn (fun _ hx=>hx)
  have hm:Measurable (E.piecewise (fun x:S=>surfaceGradient M b x) (fun _=>0)):=
    hC'.measurable_piecewise continuous_const.continuousOn (hM.1.measurableSet.preimage measurable_subtypeVal)
  obtain ⟨A,hA⟩:=hM.1.bddAbove_image (f:=fun q=>‖surfaceGradient M b q‖) hC.norm
  refine ⟨hm,max 0 A,le_max_left _ _,?_⟩
  intro x
  unfold physicalSurfaceGradient
  by_cases hx:(x:V)∈M
  · rw [if_pos hx]
    exact (hA (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [if_neg hx,norm_zero]
    exact le_max_left _ _

end YauGap.Rotation
