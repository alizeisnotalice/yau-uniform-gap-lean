module

public import YauGap.Sampling.ActualSpatialCutoffScale
public import YauGap.Rotation.ContactCutoffTrace

/-! # Intrinsic trace gradient chain rules for the actual cutoffs -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set Metric Matrix
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation
variable {n:ℕ} {M:Set (E (n+2))} {O:Set (E n)} {X:E n→E (n+2)} {a:E n}

def actualSpatialChartGradLinear (X:E n→E (n+2)) (a:E n) :
    (E n→L[ℝ]ℝ)→ₗ[ℝ]E (n+2) where
  toFun L:=fderiv ℝ X a (∑i,((metric X a)⁻¹ *ᵥ fun j=>L (coordinateVector j)) i • coordinateVector i)
  map_add' L N:=by
    have he (j:Fin n):(L+N) (coordinateVector j)=L (coordinateVector j)+N (coordinateVector j):=rfl
    simp only [he,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib,add_smul,map_add]
  map_smul' t L:=by
    have he (j:Fin n):(t•L) (coordinateVector j)=t*L (coordinateVector j):=rfl
    simp only [he,Matrix.mulVec,dotProduct,mul_left_comm _ t,←Finset.mul_sum,
      ←smul_smul,←Finset.smul_sum,map_smul,RingHom.id_apply]

theorem actualSpatialChartGrad_eq (X:E n→E (n+2)) (a:E n) (f:E n→ℝ) :
    chartGradAlong X f a=actualSpatialChartGradLinear X a (fderiv ℝ f a):=rfl

theorem actualSpatialChartGrad_mul (X:E n→E (n+2)) {a:E n} {f g:E n→ℝ}
    (hf:DifferentiableAt ℝ f a) (hg:DifferentiableAt ℝ g a) :
    chartGradAlong X (fun x=>f x*g x) a=
      f a•chartGradAlong X g a+g a•chartGradAlong X f a := by
  simp only [actualSpatialChartGrad_eq]
  have he : fderiv ℝ (fun x=>f x*g x) a=f a•fderiv ℝ g a+g a•fderiv ℝ f a:=(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [he,map_add,map_smul,map_smul]

theorem actualSpatialChartGrad_comp (X:E n→E (n+2)) {a:E n} {f:E n→ℝ}
    {g:ℝ→ℝ} (hf:DifferentiableAt ℝ f a) (hg:DifferentiableAt ℝ g (f a)) :
    chartGradAlong X (g∘f) a=deriv g (f a)•chartGradAlong X f a := by
  simp only [actualSpatialChartGrad_eq]
  rw [(hg.hasDerivAt.comp_hasFDerivAt a hf.hasFDerivAt).fderiv,map_smul]

theorem actualSpatialChartGrad_min_zero (X:E n→E (n+2)) {a:E n} {f:E n→ℝ}
    (hf:∀x,0≤f x) (ha:f a=0) : chartGradAlong X f a=0 := by
  have h: IsLocalMin f a:=Eventually.of_forall (fun x=>by rw [ha];exact hf x)
  rw [actualSpatialChartGrad_eq,h.fderiv_eq_zero,map_zero]

/-- Chart gradient inequalities descend to the actual surface measure
by the area formula. No ambient Rademacher assertion is applied at
surface points. -/
theorem actualSpatial_chart_ae (hM:Hypersurface M) {P:E (n+2)→Prop}
    (hP:MeasurableSet {x|P x})
    (hLocal:∀O X,Patch M O X→∀ᵐ x∂volume.restrict O,P (X x)) :
    ∀ᵐ x∂surfaceMeasure M,P x := by
  have hLoc (O:Set (E n)) (X:E n→E (n+2)) (hX:Patch M O X):
      ∀ᵐ x∂(surfaceMeasure M).restrict (X '' O),P x:=by
    rw [Area.surfaceMeasure_chart hX hX.1.measurableSet (Subset.rfl:O⊆O)]
    apply (ae_map_iff (Area.aemeasurable_chart (Area.regular_of_patch hX) hX.1.measurableSet (Subset.rfl:O⊆O)) hP).2
    exact (Area.chartMeasure_ac X O).ae_le (hLocal O X hX)
  have hchart (x:M):∃ O X V,Patch M O X ∧ IsOpen V ∧ x.val∈V ∧ X '' O=M∩V:=by
    obtain ⟨O,X,hX,hx⟩:=hM.2.2.2.1 x.val x.property
    obtain ⟨V,hV,he⟩:=hX.2.2.2.2
    rw [he] at hx
    exact ⟨O,X,V,hX,hV,hx.2,he⟩
  choose O X W hX hW hPt hImg using hchart
  obtain ⟨I,hI⟩:=hM.1.elim_finite_subcover W hW (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hPt _⟩)
  have hCover:(⋃ i∈I,X i '' O i)=M:=by
    apply Set.Subset.antisymm
    · intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨i,hi,hx⟩:=hx
      rw [hImg i] at hx
      exact hx.1
    · intro x hx
      have H:=hI hx
      simp only [mem_iUnion] at H
      obtain ⟨i,hi,hv⟩:=H
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,(hImg i).symm ▸ ⟨hx,hv⟩⟩⟩
  have hAE:∀ᵐ x∂(surfaceMeasure M).restrict M,P x:=by
    have H:∀ᵐ x∂(surfaceMeasure M).restrict (⋃ i∈I,X i '' O i),P x:=
      (ae_restrict_biUnion_finset_iff _ I P).mpr (fun i _=>hLoc _ _ (hX i))
    rwa [hCover] at H
  have heq:(surfaceMeasure M).restrict M=surfaceMeasure M:=by
    unfold surfaceMeasure
    rw [Measure.restrict_restrict_of_subset (Subset.rfl:M⊆M)]
  rwa [heq] at hAE

theorem actualSpatial_intrinsic_mul_ae (hM:Hypersurface M) {f g:E (n+2)→ℝ}
    (hf:ContDiff ℝ ∞ f) {L:ℝ≥0} (hg:LipschitzWith L g) :
    intrinsicTraceGradient M (fun x=>f x*g x)=ᵐ[surfaceMeasure M]
      fun x=>f x•intrinsicTraceGradient M g x+g x•intrinsicTraceGradient M f x := by
  let P:=fun x=>intrinsicTraceGradient M (fun x=>f x*g x) x=
    f x•intrinsicTraceGradient M g x+g x•intrinsicTraceGradient M f x
  have hP:MeasurableSet {x|P x}:=measurableSet_eq_fun (intrinsicTraceGradient_measurable hM _)
    ((hf.continuous.measurable.smul (intrinsicTraceGradient_measurable hM _)).add
      (hg.continuous.measurable.smul (intrinsicTraceGradient_measurable hM _)))
  apply actualSpatial_chart_ae hM hP
  intro O X hX
  filter_upwards [chartTrace_ae_diff hX hg,ae_restrict_mem (μ:=volume) hX.1.measurableSet] with a hga ha
  have hfa : DifferentiableAt ℝ (f∘X) a:=
    ((hf.differentiable (by simp) _).comp a ((hX.2.1.contDiffAt (hX.1.mem_nhds ha)).differentiableAt (by simp)))
  dsimp [P]
  rw [intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha]
  exact actualSpatialChartGrad_mul X hfa hga

theorem actualSpatial_intrinsic_comp_ae (hM:Hypersurface M) {f:E (n+2)→ℝ}
    {L:ℝ≥0} (hf:LipschitzWith L f) {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) :
    intrinsicTraceGradient M (g∘f)=ᵐ[surfaceMeasure M]
      fun x=>deriv g (f x)•intrinsicTraceGradient M f x := by
  let P:=fun x=>intrinsicTraceGradient M (g∘f) x=deriv g (f x)•intrinsicTraceGradient M f x
  have hP:MeasurableSet {x|P x}:=measurableSet_eq_fun (intrinsicTraceGradient_measurable hM _)
    (((measurable_deriv g).comp hf.continuous.measurable).smul (intrinsicTraceGradient_measurable hM _))
  apply actualSpatial_chart_ae hM hP
  intro O X hX
  filter_upwards [chartTrace_ae_diff hX hf,ae_restrict_mem (μ:=volume) hX.1.measurableSet] with a hfa ha
  dsimp [P]
  rw [intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha]
  exact actualSpatialChartGrad_comp X hfa (hg.differentiable (by simp) _)

end YauGap.Sampling
