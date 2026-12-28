module

public import YauGap.Hodge.LaplaceRange
public import YauGap.Hodge.GradientEnergy

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- Divergence of the one-form's metric dual, as continuous scalar data on the sphere. -/
def roundDivergenceMap (V : LocalAmbient n → LocalAmbient n) (hV : ContDiff ℝ ∞ V) :
    C(RoundSphere n, ℝ) :=
  ⟨fun q => sphereDivergence (radialTangentField V) q.val, by
    apply (continuous_iff_continuousAt.mpr fun q => ?_)
    have hq : ‖q.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using q.property
    have hq0 : q.val ≠ 0 := by intro h; simp [h] at hq
    have hC := continuousAt_sphereDivergence_of_contDiffAt
      ((contDiffAt_radialTangentField hq0 (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).of_le (by simp))
    exact hC.comp continuous_subtypeVal.continuousAt⟩

theorem roundAverage_roundDivergenceMap (V : LocalAmbient n → LocalAmbient n)
    (hV : ContDiff ℝ ∞ V) : roundAverage n (roundDivergenceMap V hV) = 0 := by
  let W := radialTangentField V
  have hW (q : LocalAmbient n) (hq : q ≠ 0) : ContDiffAt ℝ ∞ W q :=
    contDiffAt_radialTangentField hq hV.contDiffAt
  have hSt := integral_sphereDivergence_eq_zero_of_punctured hW
    (fun q _ => inner_radialTangentField_position V q)
  have hμ : (roundVolume n).map Subtype.val =
      (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) := by
    rw [roundVolume, map_comap_subtypeVal isClosed_sphere.measurableSet]
  have hC : ContinuousOn (sphereDivergence W) (sphere 0 1) := by
    intro q hq
    have hq1 : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq1
    exact (continuousAt_sphereDivergence_of_contDiffAt ((hW q hq0).of_le (by simp))).continuousWithinAt
  have hI : (∫ q : RoundSphere n, sphereDivergence W q.val ∂roundVolume n) = 0 := by
    have hm : AEStronglyMeasurable (sphereDivergence W) ((roundVolume n).map Subtype.val) := by
      rw [hμ]
      exact hC.aestronglyMeasurable isClosed_sphere.measurableSet
    rw [← integral_map measurable_subtypeVal.aemeasurable hm, hμ]
    exact hSt
  rw [roundAverage_apply]
  change (∫ q : RoundSphere n, sphereDivergence W q.val ∂roundVolume n) / (roundVolume n).real univ = 0
  rw [hI, zero_div]

/-- A smooth one-form is approximated by a gradient plus smooth residuals
whose divergence tends uniformly to zero and whose exterior derivative energy
equals that of the original one-form on the whole sphere. -/
theorem exists_coexact_approximants_of_smooth {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) :
    ∃ A : ℕ → SmoothSphereTests n,
      ∃ hη : ∀ j, ContDiff ℝ ∞ (fun q => V q - gradient (A j).val q),
        Tendsto (fun j => roundDivergenceMap (fun q => V q - gradient (A j).val q) (hη j)) atTop (𝓝 0) ∧
        ∀ j q, ‖q‖ = 1 →
          exteriorEnergy (fun y => V y - gradient (A j).val y) q = exteriorEnergy V q := by
  obtain ⟨A, hA⟩ := exists_laplace_approximants (roundDivergenceMap V hV)
    (roundAverage_roundDivergenceMap V hV)
  have hG j : ContDiff ℝ ∞ (gradient (A j).val) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_sphereGradient_of_contDiffAt (A j).property.contDiffAt
  have hη (j : ℕ) : ContDiff ℝ ∞ (fun q => V q - gradient (A j).val q) := hV.sub (hG j)
  refine ⟨A, hη, ?_, fun j _ hq => exteriorEnergy_sub_gradient hV (A j).property hq⟩
  have hConst : Tendsto (fun _ : ℕ => roundDivergenceMap V hV) atTop
      (𝓝 (roundDivergenceMap V hV)) := tendsto_const_nhds
  have hT := hConst.sub hA
  rw [sub_self] at hT
  refine hT.congr ?_
  intro j
  apply ContinuousMap.ext
  intro q
  have hq : ‖q.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using q.property
  change sphereDivergence (radialTangentField V) q.val - roundLaplacian (A j).val q.val =
    sphereDivergence (radialTangentField (fun y => V y - gradient (A j).val y)) q.val
  exact (divergence_radialTangentField_sub_gradient hV (A j).property hq).symm

end

end YauGap.Hodge
