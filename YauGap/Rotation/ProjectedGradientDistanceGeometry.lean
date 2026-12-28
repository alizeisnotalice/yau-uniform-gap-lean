module

public import YauGap.Rotation.ContactCutoffTrace
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric YauGap Geometry
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))} {O:Set (E n)} {X:E n→E (n+2)}
local notation "V" => E (n+2)

theorem rotated_patch (e:V≃ₗᵢ[ℝ]V) (hX:Patch M O X) : Patch (e '' M) O (e∘X) := by
  refine ⟨hX.1,e.toContinuousLinearEquiv.contDiff.comp_contDiffOn hX.2.1,?_,?_,?_⟩
  · intro x hx
    change Function.Injective (fderiv ℝ (e.toContinuousLinearEquiv∘X) x)
    rw [fderiv_comp x e.toContinuousLinearEquiv.differentiableAt ((hX.2.1.contDiffAt (hX.1.mem_nhds hx)).differentiableAt (by simp)),
      e.toContinuousLinearEquiv.fderiv]
    exact e.injective.comp (hX.2.2.1 x hx)
  · exact e.isometry.isEmbedding.comp hX.2.2.2.1
  · obtain ⟨W,hW,hEq⟩:=hX.2.2.2.2
    refine ⟨e '' W,e.toHomeomorph.isOpenMap W hW,?_⟩
    rw [←show Set.image e (Set.image X O)=Set.image (e∘X) O by rw [image_image];rfl,hEq,image_inter e.injective]

theorem rotated_fderiv (e:V≃ₗᵢ[ℝ]V) (hX:Patch M O X) {x:E n} (hx:x∈O) :
    fderiv ℝ (e∘X) x=e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ X x) := by
  change fderiv ℝ (e.toContinuousLinearEquiv∘X) x=_
  rw [fderiv_comp x e.toContinuousLinearEquiv.differentiableAt
    ((hX.2.1.contDiffAt (hX.1.mem_nhds hx)).differentiableAt (by simp)),e.toContinuousLinearEquiv.fderiv]

theorem rotated_fderiv₂ (e:V≃ₗᵢ[ℝ]V) (hX:Patch M O X) {x:E n} (hx:x∈O)
    (u v:E n) : fderiv ℝ (fderiv ℝ (e∘X)) x u v=e (fderiv ℝ (fderiv ℝ X) x u v) := by
  let A := ContinuousLinearMap.compL ℝ (E n) V V e.toContinuousLinearEquiv.toContinuousLinearMap
  have hEq : fderiv ℝ (e∘X)=ᶠ[𝓝 x] A∘fderiv ℝ X := by
    filter_upwards [hX.1.mem_nhds hx] with z hz
    exact rotated_fderiv e hX hz
  have hD : ContDiffAt ℝ 1 (fderiv ℝ X) x :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hx)).fderiv_right (by simp)
  rw [hEq.fderiv_eq,fderiv_comp x A.differentiableAt (hD.differentiableAt (by simp)),A.fderiv]
  rfl

theorem rotated_metric (e:V≃ₗᵢ[ℝ]V) (hX:Patch M O X) {x:E n} (hx:x∈O) :
    metric (e∘X) x=metric X x := by
  unfold metric Matrix.gram
  rw [rotated_fderiv e hX hx]
  ext i j
  exact e.inner_map_map _ _

theorem rotated_tangent (e:V≃ₗᵢ[ℝ]V) (hX:Patch M O X) {x:E n} (hx:x∈O) (z:V) :
    tangent (e∘X) x (e z)=e (tangent X x z) := by
  unfold tangent
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · obtain ⟨v,hv⟩:=Submodule.starProjection_apply_mem (LinearMap.range (fderiv ℝ X x).toLinearMap) z
    refine ⟨v,?_⟩
    change fderiv ℝ (e∘X) x v=e ((LinearMap.range (fderiv ℝ X x).toLinearMap).starProjection z)
    rw [rotated_fderiv e hX hx]
    exact congrArg e hv
  · intro w hw
    obtain ⟨v,hv⟩:=hw
    change fderiv ℝ (e∘X) x v=w at hv
    rw [rotated_fderiv e hX hx] at hv
    rw [←hv]
    change ⟪e z-e ((LinearMap.range (fderiv ℝ X x).toLinearMap).starProjection z),e (fderiv ℝ X x v)⟫_ℝ=0
    rw [←map_sub,e.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ ⟨v,rfl⟩

theorem rotated_contract (e:V≃ₗᵢ[ℝ]V) (hX:Patch M O X) {x:E n} (hx:x∈O) :
    contract (e∘X) x (e∘X)=e (contract X x X) := by
  unfold contract
  rw [rotated_metric e hX hx]
  simp only [map_sum,map_smul,rotated_fderiv₂ e hX hx]

theorem rotated_normalTrace (e:V≃ₗᵢ[ℝ]V) (hX:Patch M O X) {x:E n} (hx:x∈O) :
    normalTrace (e∘X) x=e (normalTrace X x) := by
  rw [normalTrace,normalTrace,rotated_contract e hX hx,rotated_tangent e hX hx,map_sub]

theorem rotated_hypersurface (e:V≃ₗᵢ[ℝ]V) (hM:Hypersurface M) : Hypersurface (e '' M) := by
  refine ⟨hM.1.image e.continuous,hM.2.1.image _ e.continuous.continuousOn,?_,?_,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    rw [e.norm_map]; exact hM.2.2.1 x hx
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨O,X,hX,y,hy,rfl⟩:=hM.2.2.2.1 x hx
    exact ⟨O,e∘X,rotated_patch e hX,y,hy,rfl⟩
  · intro O X hX x hx
    have hM' : e.symm '' (e '' M)=M := by rw [image_image]; simp
    have hX' : Patch M O (e.symm∘X) := hM' ▸ rotated_patch e.symm hX
    have h := hM.2.2.2.2 O (e.symm∘X) hX' x hx
    rw [rotated_normalTrace e.symm hX hx] at h
    change e.symm (normalTrace X x)-⟪e.symm (normalTrace X x),e.symm (X x)⟫_ℝ • e.symm (X x)=0 at h
    rw [e.symm.inner_map_map,←map_smul,←map_sub] at h
    exact e.symm.injective (h.trans (map_zero _).symm)

theorem rotated_area_map (e:V≃ₗᵢ[ℝ]V) (hM:Hypersurface M) :
    Measure.map e (surfaceMeasure M)=surfaceMeasure (e '' M) := by
  unfold surfaceMeasure
  ext S hS
  rw [Measure.map_apply e.continuous.measurable hS,
    Measure.restrict_apply (e.continuous.measurable hS),Measure.restrict_apply hS]
  have hPre : Set.preimage e (S∩Set.image e M)=Set.preimage e S∩M := by
    rw [preimage_inter,preimage_image_eq _ e.injective]
  rw [←hPre]
  exact (e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n).measure_preimage
    ((hS.inter ((hM.1.image e.continuous).isClosed.measurableSet)).nullMeasurableSet)
  
theorem rotated_trace_gradient (e:V≃ₗᵢ[ℝ]V) (hM:Hypersurface M)
    (f:V→ℝ) {y:V} (hy:y∈M) :
    intrinsicTraceGradient (e '' M) f (e y)=e (intrinsicTraceGradient M (f∘e) y) := by
  obtain ⟨O,X,hX,x,hx,rfl⟩:=hM.2.2.2.1 y hy
  change intrinsicTraceGradient (Set.image e M) f ((e∘X) x)=_
  rw [intrinsicTraceGradient_eq_chart (rotated_patch e hX) hx,
      intrinsicTraceGradient_eq_chart hX hx]
  unfold chartGradAlong chartGradCoeffs
  rw [rotated_metric e hX hx,rotated_fderiv e hX hx]
  rfl

end YauGap.Rotation
