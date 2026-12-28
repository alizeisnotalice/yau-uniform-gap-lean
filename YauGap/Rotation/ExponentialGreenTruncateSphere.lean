module
public import YauGap.Rotation.ExponentialGreenTruncate

@[expose] public noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A radial truncated potential is locally constant near each pole. -/
theorem greenTruncatedPotential_eq_near_zero (n:ℕ) {weight:ℝ} {F:ℝ→ℝ}
    (hω:0<weight) (hF:ContinuousOn F (Ioo 0 π)) (j:ℕ) {l:ℝ} (hl:l≤greenTruncateScale j):
    greenTruncatedPotential n weight F j l=greenTruncatedPotential n weight F j 0:=by
  have hC:=greenTruncatedFlux_continuous n hω hF j
  have he:(∫ a in (0:ℝ)..l,greenTruncatedFlux n weight F j a)=0:=by
    calc
      _=∫ a in (0:ℝ)..l,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro a ha
        have hap:a≤greenTruncateScale j:=ha.2.trans (max_le (greenTruncateScale_pos j).le hl)
        simp [greenTruncatedFlux,greenFluxCutoff_eq_zero j (Or.inl hap)]
      _=0:=intervalIntegral.integral_zero
  have hh:=intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) (π/2) 0)
    (hC.intervalIntegrable (μ:=volume) 0 l)
  rw [he,add_zero] at hh
  exact hh.symm

theorem greenTruncatedPotential_eq_near_pi (n:ℕ) {weight:ℝ} {F:ℝ→ℝ}
    (hω:0<weight) (hF:ContinuousOn F (Ioo 0 π)) (j:ℕ) {l:ℝ} (hl:π-greenTruncateScale j≤l):
    greenTruncatedPotential n weight F j l=greenTruncatedPotential n weight F j π:=by
  have hC:=greenTruncatedFlux_continuous n hω hF j
  have he:(∫ a in π..l,greenTruncatedFlux n weight F j a)=0:=by
    rw [←intervalIntegral.integral_zero (a:=π) (b:=l)]
    apply intervalIntegral.integral_congr
    intro a ha
    have hap:π-greenTruncateScale j≤a:=(le_min (by linarith [greenTruncateScale_pos j]) hl).trans ha.1
    simp [greenTruncatedFlux,greenFluxCutoff_eq_zero j (Or.inr hap)]
  have hh:=intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) (π/2) π)
    (hC.intervalIntegrable (μ:=volume) π l)
  rw [he,add_zero] at hh
  exact hh.symm

/-- Genuine ambient C¹ extension of the truncated radial primitive. The
apparent acos singularities are in open neighborhoods where the potential
has already become constant. -/
theorem greenTruncatedPotential_spherical_C1 (n:ℕ) {weight:ℝ} {F:ℝ→ℝ}
    (hω:0<weight) (hF:ContinuousOn F (Ioo 0 π)) (j:ℕ) (y:V):
    ContDiff ℝ 1 (fun z:V=>greenTruncatedPotential n weight F j (Real.arccos ⟪y,z⟫_ℝ)):=by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h1:⟪y,z⟫_ℝ=1
  · have hA:Continuous (fun x:V=>Real.arccos ⟪y,x⟫_ℝ):=Real.continuous_arccos.comp (innerSL ℝ y).continuous
    have hNear:∀ᶠ x in 𝓝 z,Real.arccos ⟪y,x⟫_ℝ<greenTruncateScale j:=by
      have hh:Real.arccos ⟪y,z⟫_ℝ<greenTruncateScale j:=by
        rw [h1,Real.arccos_one]
        exact greenTruncateScale_pos j
      exact hA.continuousAt.tendsto (Iio_mem_nhds hh)
    have he:(fun x:V=>greenTruncatedPotential n weight F j (Real.arccos ⟪y,x⟫_ℝ))=ᶠ[𝓝 z]
      fun _=>greenTruncatedPotential n weight F j 0:=hNear.mono fun x hx=>
        greenTruncatedPotential_eq_near_zero n hω hF j hx.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · by_cases h2:⟪y,z⟫_ℝ= -1
    · have hA:Continuous (fun x:V=>Real.arccos ⟪y,x⟫_ℝ):=Real.continuous_arccos.comp (innerSL ℝ y).continuous
      have hNear:∀ᶠ x in 𝓝 z,π-greenTruncateScale j<Real.arccos ⟪y,x⟫_ℝ:=by
        have hh:π-greenTruncateScale j<Real.arccos ⟪y,z⟫_ℝ:=by
          rw [h2,Real.arccos_neg_one]
          linarith [greenTruncateScale_pos j]
        exact hA.continuousAt.tendsto (Ioi_mem_nhds hh)
      have he:(fun x:V=>greenTruncatedPotential n weight F j (Real.arccos ⟪y,x⟫_ℝ))=ᶠ[𝓝 z]
        fun _=>greenTruncatedPotential n weight F j π:=hNear.mono fun x hx=>
          greenTruncatedPotential_eq_near_pi n hω hF j hx.le
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact (greenTruncatedPotential_C1 n hω hF j).contDiffAt.comp z
        ((Real.contDiffAt_arccos h2 h1).comp z (innerSL ℝ y).contDiff.contDiffAt)

end YauGap.Rotation
