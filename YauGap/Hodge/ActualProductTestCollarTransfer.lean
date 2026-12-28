module

public import YauGap.Hodge.ActualProductTestFlatCollar
public import YauGap.Rotation.ProjectedGradientDistanceRademacher
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling MeasureTheory.Measure
variable {n:ℕ}
local instance : (volume:Measure (E n×ℝ)).IsAddHaarMeasure := by
  change ((volume:Measure (E n)).prod (volume:Measure ℝ)).IsAddHaarMeasure
  infer_instance

theorem actualProduct_collar_ae_pullback_volume
    {M:Set (E (n+2))} {c:Round n→Bool} {q:E (n+2)} (P:TangentialApproxCollar M c q)
    {Good:E n×ℝ→Prop} (hGood:∀ᵐ p∂(volume:Measure (E n×ℝ)),Good p) :
    ∀ᵐ y∂sphereVolume n, y∈P.W→Good (P.coord y):=by
  let e:=coordinateFaceSplit (Fin.last n)
  have hMap:MeasureTheory.QuasiMeasurePreserving e (volume:Measure (E (n+1))) (volume:Measure (E n×ℝ)):=by
    have : IsAddHaarMeasure ((volume:Measure (E (n+1))).map e):=
      e.isAddHaarMeasure_map _
    exact ⟨e.continuous.measurable.aemeasurable,absolutelyContinuous_isAddHaarMeasure _ _⟩
  have hGoodE:∀ᵐ u∂(volume:Measure (E (n+1))),Good (e u):=hMap.ae hGood
  let S:={u:E (n+1)| e u∈closedBall (P.x,0) P.r ∧ ¬Good (e u)}
  have hNull: (volume:Measure (E (n+1))) S=0:=by
    apply measure_mono_null _ (ae_iff.mp hGoodE)
    exact fun x hx=>hx.2
  have hNullHE:(μHE[n+1]:Measure (E (n+1))) S=0:=by
    have he : (μHE[Module.finrank ℝ (E (n+1))]:Measure (E (n+1)))=volume:=InnerProductSpace.euclideanHausdorffMeasure_eq_volume
    have he' : (μHE[n+1]:Measure (E (n+1)))=volume:=by simpa only[finrank_euclideanSpace_fin] using he
    rwa[he']
  have hSmooth:ContDiffOn ℝ ∞ P.param (closedBall (P.x,0) P.r):=fun p hp=>(P.smoothParam p hp).contDiffWithinAt
  obtain ⟨L,hL⟩:=hSmooth.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hLip:LipschitzOnWith (L*‖e.toContinuousLinearMap‖₊) (P.param∘e) S:=
    by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      refine (hL.dist_le_mul (e u) hu.1 (e v) hv.1).trans ?_
      have he:dist (e u) (e v)≤(‖e.toContinuousLinearMap‖₊:ℝ)*dist u v:=
        e.toContinuousLinearMap.lipschitzWith.dist_le_mul u v
      simpa only [NNReal.coe_mul,mul_assoc] using mul_le_mul_of_nonneg_left he L.coe_nonneg
  have hImg: (μHE[n+1]:Measure (E (n+2))) ((P.param∘e) '' S)=0:=by
    apply le_antisymm _ bot_le
    have h:=euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hLip (n+1)
    rw[hNullHE,mul_zero] at h
    exact h
  rw[ae_iff,sphereVolume_eq_hausdorff_restrict,Measure.restrict_apply' isClosed_sphere.measurableSet]
  apply measure_mono_null _ hImg
  intro y hy
  have hyW:y∈P.W:=by by_contra h;exact hy.1 (fun a=>False.elim (h a))
  have hyS:y∈unitSphere n:=mem_sphere_zero_iff_norm.mp hy.2
  have h:=P.inverse y hyS hyW
  refine ⟨e.symm (P.coord y),⟨?_,?_⟩,?_⟩
  · simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.1
  · rw[ContinuousLinearEquiv.apply_symm_apply]
    exact fun he=>hy.1 (fun _=>he)
  · change P.param (e (e.symm (P.coord y)))=y
    rw[ContinuousLinearEquiv.apply_symm_apply];exact h.2

theorem actualProduct_collar_ae_pullback_trace
    {M:Set (E (n+2))} {c:Round n→Bool} {q:E (n+2)} (P:TangentialApproxCollar M c q)
    (hM:Hypersurface M) {Good:E n→Prop} (hGood:∀ᵐ p∂(volume:Measure (E n)),Good p):
    ∀ᵐ y∂surfaceMeasure M,y∈P.W→Good (P.coord y).1 := by
  let S:={u:E n| (u,(0:ℝ))∈closedBall (P.x,(0:ℝ)) P.r ∧ ¬Good u}
  have hNull: (volume:Measure (E n)) S=0:=measure_mono_null (fun u hu=>hu.2) (ae_iff.mp hGood)
  have hNullHE:(μHE[n]:Measure (E n)) S=0:=by
    have he : (μHE[Module.finrank ℝ (E n)]:Measure (E n))=volume:=InnerProductSpace.euclideanHausdorffMeasure_eq_volume
    have he' : (μHE[n]:Measure (E n))=volume:=by simpa only[finrank_euclideanSpace_fin] using he
    rwa[he']
  have hSmooth:ContDiffOn ℝ ∞ P.param (closedBall (P.x,0) P.r):=fun p hp=>(P.smoothParam p hp).contDiffWithinAt
  obtain ⟨L,hL⟩:=hSmooth.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  let J:=fun u:E n=>P.param (u,0)
  have hEmbed:LipschitzWith 1 (fun u:E n=>(u,(0:ℝ))):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y;rw[Prod.dist_eq];simp
  have hLip:LipschitzOnWith (L*1) J S:=
    by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      refine (hL.dist_le_mul (u,0) hu.1 (v,0) hv.1).trans ?_
      simpa only [NNReal.coe_mul,mul_assoc] using mul_le_mul_of_nonneg_left
        (hEmbed.dist_le_mul u v) (L.coe_nonneg)
  have hImg:(μHE[n]:Measure (E (n+2))) (J '' S)=0:=by
    apply le_antisymm _ bot_le
    have h:=euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hLip n
    rw[hNullHE,mul_zero] at h
    exact h
  rw[ae_iff,surfaceMeasure,Measure.restrict_apply' hM.1.measurableSet]
  apply measure_mono_null _ hImg
  intro y hy
  have hyW:y∈P.W:=by by_contra h;exact hy.1 (fun a=>False.elim (h a))
  have hyS:y∈unitSphere n:=hM.2.2.1 y hy.2
  have h:=P.inverse y hyS hyW
  have hzero: (P.coord y).2=0:=(P.interface y hyS (P.subsetO hyW)).mp hy.2
  have he:((P.coord y).1,(0:ℝ))=P.coord y:=by rw[←hzero]
  exact ⟨(P.coord y).1,⟨by change ((P.coord y).1,(0:ℝ))∈closedBall (P.x,0) P.r;rw[he];exact h.1,fun h=>hy.1 (fun _=>h)⟩,by unfold J;rw[he];exact h.2⟩

end YauGap.Hodge
