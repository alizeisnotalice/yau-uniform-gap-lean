module
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
namespace YauGap.Rotation

/-- Push an arbitrary bounded measurable parameter onto a compact Euclidean
set. Smoothness in the receiver then follows from the genuine parametric
integral theorem. In particular the input field itself need not be smooth. -/
theorem contDiffOn_integral_comp_bounded
    {α X Y E:Type*} [MeasurableSpace α] {m:Measure α} [IsFiniteMeasure m]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s:Set X} (hs:IsOpen s) {T:α→Y} (hm:Measurable T) {B:ℝ}(hb:∀a,‖T a‖≤B)
    {F:X→Y→E}(hF:ContDiffOn ℝ ∞ (Function.uncurry F) (s×ˢ univ)):
    ContDiffOn ℝ ∞ (fun x=>∫ a,F x (T a) ∂m) s:=by
  let η:=Measure.map T m
  let C:=closedBall (0:Y) B
  have hC:IsCompact C:=isCompact_closedBall _ _
  haveI : IsFiniteMeasure η:=MeasureTheory.Measure.isFiniteMeasure_map m T
  have hAe:∀ᵐ a ∂η,a∈C:=by
    change ∀ᵐ a ∂Measure.map T m,a∈C
    exact (ae_map_iff (μ:=m) hm.aemeasurable (p:=fun y=>y∈C) hC.measurableSet).2
      (ae_of_all _ fun a=>by simpa [C,mem_closedBall,dist_zero_right] using hb a)
  have hE:η.restrict C=η:=restrict_eq_self_of_ae_mem hAe
  have hSmooth:ContDiffOn ℝ ∞ (fun x=>∫ y in C,F x y∂η) s:=
    (hF.mono (prod_mono Subset.rfl (subset_univ _))).parametric_integral hs hC Subset.rfl (measure_ne_top _ _)
  apply hSmooth.congr
  intro x hx
  have hC1:Continuous (F x):=continuousOn_univ.mp
    (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _=>⟨hx,mem_univ _⟩))
  rw [hE]
  exact (integral_map (μ:=m) hm.aemeasurable hC1.aestronglyMeasurable).symm

end YauGap.Rotation
