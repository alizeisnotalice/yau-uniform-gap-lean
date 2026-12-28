module

public import YauGap.Limit.RescaledPullback
public import YauGap.Limit.JointHessian

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace MeasureTheory
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

variable {d n : ℕ} {M : Set (E (n + 2))}

/-- The actual pushforward of the surface measure is carried by the pulled-back
interface in the closed coordinate window. -/
theorem ae_rescaledSphereArea_mem_interface (hM : MeasurableSet M)
    {Y : E d → E (n + 2)} {Q : E (n + 2) → E d} {K : Set (E d)} {a : ℝ≥0∞}
    (hY : Measurable Y) (hQ : Measurable Q) (hYK : MeasurableSet (Y '' K))
    (hL : LeftInverse Q Y) :
    ∀ᵐ x ∂rescaledSphereArea (surfaceMeasure M) Y Q K a, Y x ∈ M := by
  unfold rescaledSphereArea
  apply Measure.ae_smul_measure
  refine (ae_map_iff hQ.aemeasurable (hM.preimage hY)).2 ?_
  filter_upwards [ae_restrict_mem (μ := surfaceMeasure M) hYK,
    ae_restrict_of_ae (ae_restrict_mem (μ := (μHE[n] : Measure (E (n + 2)))) hM)]
    with q hqK hqM
  obtain ⟨x, _, rfl⟩ := hqK
  rw [hL x]
  exact hqM

/-- The actual coordinate conormal on the interface, filled by a fixed Euclidean
unit vector off the interface. -/
def filledChartConormal (M : Set (E (n + 2))) (Y : E d → E (n + 2))
    (A : E d → E d →L[ℝ] E (n + 2)) (ν : E (n + 2) → E (n + 2))
    (e : sphere (0 : E d) 1) : E d → E d := by
  classical
  exact (Y ⁻¹' M).piecewise (fun x => ContinuousLinearMap.adjoint (A x) (ν (Y x)))
    (fun _ => e.val)

theorem measurable_filledChartConormal (hM : MeasurableSet M)
    {Y : E d → E (n + 2)} (hY : Measurable Y)
    {A : E d → E d →L[ℝ] E (n + 2)} (hA : Measurable A)
    {ν : E (n + 2) → E (n + 2)} (hν : Measurable ν) (e : sphere (0 : E d) 1) :
    Measurable (filledChartConormal M Y A ν e) := by
  classical
  have hB := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E d)
    (F := E (n + 2))).continuous.measurable.comp hA
  have hEval : Measurable (fun z : (E (n + 2) →L[ℝ] E d) × E (n + 2) => z.1 z.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  exact (hEval.comp (hB.prodMk (hν.comp hY))).piecewise (hM.preimage hY) measurable_const

/-- The pulled-back area agrees with its compact-subtype representation in the joint
position–normal limit, even when the boundary carries surface mass. -/
theorem integral_compact_rescaledSphereArea
    {Y : E d → E (n + 2)} {Q : E (n + 2) → E d} {K : Set (E d)} {a : ℝ≥0∞}
    (hQ : Measurable Q) (hK : MeasurableSet K) (hYK : MeasurableSet (Y '' K))
    (hL : LeftInverse Q Y)
    (hfin : rescaledSphereArea (surfaceMeasure M) Y Q K a K ≠ ⊤)
    {f : E d → ℝ} (hf : Measurable f) :
    (∫ x : K, f x.val ∂(compactAreaMeasure (rescaledSphereArea (surfaceMeasure M) Y Q K a)
      hfin : Measure K)) = ∫ x, f x ∂rescaledSphereArea (surfaceMeasure M) Y Q K a := by
  rw [← integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable,
    compactAreaMeasure_map _ hK hfin, rescaledSphereArea_supported hQ hK hYK hL]

end YauGap.Limit
