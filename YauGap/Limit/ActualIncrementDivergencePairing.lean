module
public import YauGap.Limit.ActualIncrementDivergenceColumns

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

section Generic
variable {X H F:Type*}[MeasurableSpace X][NormedAddCommGroup H][InnerProductSpace ℝ H]
  [NormedAddCommGroup F][InnerProductSpace ℝ F] {μ:Measure X}

theorem actualL2_mapped_pair_eq (A:H→L[ℝ]F) (u:Lp H 2 μ) {g:X→F}(hg:MemLp g 2 μ):
    ⟪A.compLpL 2 μ u,hg.toLp g⟫_ℝ=∫x,⟪A (u x),g x⟫_ℝ∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL u,hg.coeFn_toLp] with x h1 h2
  rw [h1,h2]

/-- Exact continuity of all fixed Hilbert L² tests of an actual field
and of its continuously mapped columns. Useful for weak derivative limits. -/
theorem actualL2_mapped_pair_tendsto (A:H→L[ℝ]F){g:X→F}(hg:MemLp g 2 μ)
    {u:ℕ→Lp H 2 μ}{v:Lp H 2 μ}(hU:Tendsto u atTop (𝓝 v)):
    Tendsto (fun j=>∫x,⟪A (u j x),g x⟫_ℝ∂μ) atTop
      (𝓝 (∫x,⟪A (v x),g x⟫_ℝ∂μ)):=by
  have h:=((A.compLpL 2 μ).continuous.tendsto v).comp hU
  have hh:=h.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=hg.toLp g))
  rw [actualL2_mapped_pair_eq A v hg] at hh
  exact hh.congr' (Eventually.of_forall fun j=>actualL2_mapped_pair_eq A (u j) hg)

end Generic

variable {n:ℕ}
theorem actual_normalized_test_memLp {H:Type*}[NormedAddCommGroup H][NormedSpace ℝ H]
    {μ:Measure (RoundSphere n)}[IsFiniteMeasure μ]
    {g:RoundSphere n→H}(hg:Continuous g):
    MemLp g 2 μ:=by
  obtain ⟨C,hC,hB⟩:=continuous_sphere_bounded hg
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ hB)

end YauGap.Limit
