module

public import YauGap.Sampling.VolumeCover
public import YauGap.Sampling.VolumeKernels

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The local Riesz kernel with its diagonal assigned zero. The diagonal
assignment is irrelevant for integration against ambient laws with no
atoms. -/
noncomputable def volumeSegmentKernel (n : ℕ) (r : ℝ) (v y : X) : ℝ≥0∞ :=
  {p : X × X | 0 < dist p.2 p.1 ∧ dist p.2 p.1 < 2 * r}.indicator
    (fun p => ENNReal.ofReal (1 / dist p.2 p.1 ^ n)) (v, y)

theorem measurable_volumeSegmentKernel (n : ℕ) (r : ℝ) :
    Measurable (Function.uncurry (volumeSegmentKernel (X := X) n r)) := by
  exact ((measurable_const.div ((measurable_snd.dist measurable_fst).pow_const n)).ennreal_ofReal).indicator
    ((measurableSet_lt measurable_const (measurable_snd.dist measurable_fst)).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))

/-- Dominate the local kernel by its dyadic annuli, with neither the
diagonal nor the finite comparison radius lost in the decomposition. -/
theorem volumeSegmentKernel_le_tsum_annular (n : ℕ) {r : ℝ} (hr : 0 < r) (v y : X) :
    volumeSegmentKernel n r v y ≤
      ∑' j : ℕ, volumeAnnularKernel n (volumeDyadicRadius r j) v y := by
  classical
  let U : Set (X × X) := {p | 0 < dist p.2 p.1 ∧ dist p.2 p.1 < 2 * r}
  by_cases hU : (v, y) ∈ U
  · have hd : 0 < dist y v ∧ dist y v < 2 * r := hU
    have hex : ∃ j, volumeDyadicRadius r j ≤ dist y v ∧
        dist y v < 2 * volumeDyadicRadius r j := by
      by_cases hnear : dist y v < r
      · exact exists_volumeDyadic_band hd.1 hnear
      · exact ⟨0, by simpa [volumeDyadicRadius] using (le_of_not_gt hnear),
          by simpa [volumeDyadicRadius] using hd.2⟩
    obtain ⟨j, hj⟩ := hex
    have hj' : (v, y) ∈ {p : X × X | volumeDyadicRadius r j ≤ dist p.2 p.1 ∧
      dist p.2 p.1 < 2 * volumeDyadicRadius r j} := hj
    have heq : volumeSegmentKernel n r v y = volumeAnnularKernel n (volumeDyadicRadius r j) v y := by
      rw [volumeSegmentKernel, indicator_of_mem hU, volumeAnnularKernel, indicator_of_mem hj']
    rw [heq]
    exact le_tsum (fun i : ℕ => volumeAnnularKernel n (volumeDyadicRadius r i) v y) j
  · rw [volumeSegmentKernel, indicator_of_notMem hU]
    exact zero_le

/-- Integrate the local segment estimate against the retained heat law.
This is the nonnegative Tonelli reduction to the shell potentials used
in the pointwise trace estimate. -/
theorem lintegral_segment_deviation_le_annular_sum
    (ν π : Measure X) [SFinite ν] [SFinite π] (n : ℕ) {r : ℝ} (hr : 0 < r)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (f d : X → ℝ≥0∞) (hf : Measurable f)
    (hpoint : ∀ᵐ y ∂π,
      d y ≤ C * (∫⁻ v, f v * volumeSegmentKernel n r v y ∂ν)) :
    (∫⁻ y, d y ∂π) ≤ C *
      (∑' j : ℕ, ∫⁻ v, f v * volumeAnnularPotential π n (volumeDyadicRadius r j) v ∂ν) := by
  let L (y v : X) := f v * volumeSegmentKernel n r v y
  let K (j : ℕ) (y v : X) := f v * volumeAnnularKernel n (volumeDyadicRadius r j) v y
  have hLm : Measurable (Function.uncurry L) :=
    (hf.comp measurable_snd).mul ((measurable_volumeSegmentKernel n r).comp measurable_swap)
  have hKm (j : ℕ) : Measurable (Function.uncurry (K j)) :=
    (hf.comp measurable_snd).mul ((measurable_volumeAnnularKernel n _).comp measurable_swap)
  have hlocal : (∫⁻ y, d y ∂π) ≤ C * (∫⁻ y, (∫⁻ v, L y v ∂ν) ∂π) := by
    rw [← lintegral_const_mul' _ _ hC]
    exact lintegral_mono_ae hpoint
  refine hlocal.trans ?_
  gcongr
  calc
    (∫⁻ y, (∫⁻ v, L y v ∂ν) ∂π) ≤ ∫⁻ y, (∫⁻ v, ∑' j, K j y v ∂ν) ∂π := by
      apply lintegral_mono
      intro y
      apply lintegral_mono
      intro v
      change f v * volumeSegmentKernel n r v y ≤
        ∑' j : ℕ, f v * volumeAnnularKernel n (volumeDyadicRadius r j) v y
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact volumeSegmentKernel_le_tsum_annular n hr v y
    _ = ∑' j : ℕ, (∫⁻ y, (∫⁻ v, K j y v ∂ν) ∂π) := by
      have him (j : ℕ) (y : X) : Measurable (fun v => K j y v) :=
        (hKm j).comp (measurable_const.prodMk measurable_id)
      simp_rw [lintegral_tsum (fun j => (him j _).aemeasurable)]
      exact lintegral_tsum (fun j => (hKm j).lintegral_prod_right'.aemeasurable)
    _ = ∑' j : ℕ, ∫⁻ v, f v * volumeAnnularPotential π n (volumeDyadicRadius r j) v ∂ν := by
      apply tsum_congr
      intro j
      rw [lintegral_lintegral_swap (hKm j).aemeasurable]
      apply lintegral_congr
      intro v
      change (∫⁻ y, f v * volumeAnnularKernel n (volumeDyadicRadius r j) v y ∂π) =
        f v * (∫⁻ y, volumeAnnularKernel n (volumeDyadicRadius r j) v y ∂π)
      exact lintegral_const_mul _ ((measurable_volumeAnnularKernel n _).comp
        (measurable_const.prodMk measurable_id))

end YauGap.Sampling
