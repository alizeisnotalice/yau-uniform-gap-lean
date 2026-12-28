module
public import YauGap.Rotation.RootWedgeSchur
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace YauGap.Rotation

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The actual annular piece of the volume/source inequality, with literal
metric ball support and actual upper source-area mass. Supports can be
smaller than the full balls, and no lower source mass is needed. -/
theorem root_wedge_annulus_sq (μ ν : Measure X) [SFinite μ] [SFinite ν]
    (r : ℝ) (k a : X → X → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (ha : Measurable (Function.uncurry a)) (B D : ℝ≥0∞)
    (hμ : ∀x, μ (ball x r) ≤ B)
    (hK : ∀x y, k x y ≤ D) (hSupport : ∀x y, y ∉ ball x r → k x y = 0) :
    (∫⁻ x, (∫⁻ y, k x y * a x y ∂μ)^2 ∂ν) ≤
      (D*D*B) * (∫⁻ y, ∫⁻ x in ball y r, a x y^2 ∂ν ∂μ) := by
  have hrow (x : X) : (∫⁻ y, k x y ∂μ) ≤ D*B := by
    calc
      _ ≤ ∫⁻ y, (ball x r).indicator (fun _=>D) y ∂μ := by
        apply lintegral_mono
        intro y
        by_cases hy:y∈ball x r
        · simpa only [indicator_of_mem hy] using hK x y
        · simp [hSupport x y hy, indicator_of_notMem hy]
      _ = D*μ (ball x r) := by rw [lintegral_indicator measurableSet_ball, lintegral_const,Measure.restrict_apply_univ]
      _ ≤ D*B := mul_le_mul_right (hμ x) _
  refine (root_wedge_mixed_sq μ ν k a hk ha (D*B) hrow).trans ?_
  have hPoint (y : X) : (∫⁻ x,k x y*a x y^2∂ν) ≤ D*(∫⁻ x in ball y r,a x y^2∂ν) := by
    calc
      _ ≤ ∫⁻ x, (ball y r).indicator (fun x=>D*a x y^2) x ∂ν := by
        apply lintegral_mono
        intro x
        by_cases hx:x∈ball y r
        · simpa only [indicator_of_mem hx] using mul_le_mul_left (hK x y) (a x y^2)
        · have hy:y∉ball x r:=by simpa [mem_ball,dist_comm] using hx
          simp [hSupport x y hy, indicator_of_notMem hx]
      _ = _ := by
        rw [lintegral_indicator measurableSet_ball]
        have hmeas : Measurable (fun x=>a x y^2) := (ha.comp (measurable_id.prodMk measurable_const)).pow_const 2
        exact lintegral_const_mul _ hmeas
  have hMeas : Measurable (fun y=>∫⁻ x in ball y r,a x y^2∂ν) := by
    have hjoint : Measurable (fun p : X×X => (ball p.1 r).indicator (fun x=>a x p.1^2) p.2) := by
      have hs : MeasurableSet {p : X×X | dist p.2 p.1 < r} :=
        measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
      exact ((ha.comp measurable_swap).pow_const 2).indicator hs
    have hh : Measurable (fun y=>∫⁻ x,(ball y r).indicator (fun x=>a x y^2) x ∂ν) := hjoint.lintegral_prod_right'
    convert hh using 1
    funext y
    rw [lintegral_indicator measurableSet_ball]
  calc
    _ ≤ (D*B)*(∫⁻ y,D*(∫⁻ x in ball y r,a x y^2∂ν)∂μ) :=
      mul_le_mul_right (lintegral_mono hPoint) _
    _ = _ := by rw [lintegral_const_mul _ hMeas]; ring

end YauGap.Rotation
