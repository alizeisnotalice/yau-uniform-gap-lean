module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]

/-- A kernel intrinsic to the supported trace type acts on ambient
observables via the inclusion. The left inverse is arbitrary away
from that trace. -/
noncomputable def volumeAmbientKernel (κ : Kernel X X) (e : X → S)
    (g : S → X) (hg : Measurable g) : Kernel S S :=
  (κ.map e).comap g hg

theorem isMarkovKernel_volumeAmbientKernel (κ : Kernel X X) [IsMarkovKernel κ]
    {e : X → S} (he : Measurable e) {g : S → X} (hg : Measurable g) :
    IsMarkovKernel (volumeAmbientKernel κ e g hg) := by
  let : IsMarkovKernel (κ.map e) := Kernel.IsMarkovKernel.map κ he
  exact inferInstanceAs (IsMarkovKernel ((κ.map e).comap g hg))

theorem volumeAmbientKernel_apply (κ : Kernel X X) {e : X → S} (he : Measurable e)
    {g : S → X} (hg : Measurable g) (h : Function.LeftInverse g e) (x : X) :
    volumeAmbientKernel κ e g hg (e x) = (κ x).map e := by
  rw [volumeAmbientKernel, Kernel.comap_apply, h, Kernel.map_apply _ he]

/-- The two measures in stationarity are both transported by exactly
the same inclusion. -/
theorem volumeAmbientKernel_stationary (κ : Kernel X X) (μ : Measure X)
    {e : X → S} (he : Measurable e) {g : S → X} (hg : Measurable g) (h : Function.LeftInverse g e)
    (h_stat : κ ∘ₘ μ = μ) : volumeAmbientKernel κ e g hg ∘ₘ μ.map e = μ.map e := by
  let K := volumeAmbientKernel κ e g hg
  have h_eq : K ∘ₘ μ.map e = (κ.map e) ∘ₘ μ := by
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable, Measure.bind_apply hA (κ.map e).aemeasurable,
      lintegral_map (K.measurable_coe hA) he]
    apply lintegral_congr
    intro x
    change K (e x) A = (κ.map e) x A
    rw [volumeAmbientKernel_apply κ he hg h, Kernel.map_apply _ he]
  change K ∘ₘ μ.map e = _
  rw [h_eq, ← Measure.map_comp μ κ he, h_stat]

/-- Transport of the mixed term in the heat fluctuation quadratic
form. -/
theorem integral_volumeAmbientKernel_cross (κ : Kernel X X) (μ : Measure X)
    {e : X → S} (he : Measurable e) {g : S → X} (hg : Measurable g) (h : Function.LeftInverse g e)
    (z : S → ℝ) (hz : Measurable z) [IsSFiniteKernel κ] :
    (∫ s, z s * (∫ v, z v ∂volumeAmbientKernel κ e g hg s) ∂μ.map e) =
      ∫ x, z (e x) * (∫ y, z (e y) ∂κ x) ∂μ := by
  let K := volumeAmbientKernel κ e g hg
  have h_meas : Measurable (fun s => ∫ v, z v ∂K s) :=
    (hz.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have h_cross : Measurable (fun s => z s * (∫ v, z v ∂K s)) := hz.mul h_meas
  change (∫ s, z s * (∫ v, z v ∂K s) ∂μ.map e) = _
  rw [integral_map he.aemeasurable h_cross.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change z (e x) * (∫ v, z v ∂K (e x)) = z (e x) * (∫ y, z (e y) ∂κ x)
  rw [volumeAmbientKernel_apply κ he hg h, integral_map he.aemeasurable hz.aestronglyMeasurable]

end YauGap.Sampling
