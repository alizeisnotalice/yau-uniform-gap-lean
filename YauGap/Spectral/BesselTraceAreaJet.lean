module

public import YauGap.Spectral.BesselTraceArea
public import YauGap.Spectral.BesselTraceSphereJet

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Intrinsic

namespace YauGap.Spectral

/-- The trace of the actual continuously represented mean-zero Sobolev
jet against the true area probability has the interpolated bound.
This keeps the small scalar norm (not just a bounded H¹ norm). -/
theorem bessel_trace_area_jet (n : ℕ) (hn : 0 < n) {β : ℝ}
    (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧
      ∀ {M : Set (E (n+2))}, Hypersurface M →
      ∀ (p : sphereMeanZeroSpace n) (g : E (n+2) → ℝ),
      Continuous g →
      (sphereValueL2 n p.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] g →
      (∫⁻ x, ENNReal.ofReal (‖g x‖^2) ∂areaProbability M) ≤
        C * (ENNReal.ofReal (‖sphereValueL2 n p.val‖^2))^(1-β) *
          (ENNReal.ofReal (‖sphereValueL2 n p.val‖^2) +
            D * ENNReal.ofReal ((‖p‖+1)^2))^β := by
  have hDim : Module.finrank ℝ (E (n+2)) = (n+1)+1 := by simp [E,Nat.add_assoc]
  obtain ⟨C,D,hC,hD,hT⟩ := bessel_trace_continuous_atlas n hn hDim hβ₀ hβ₁
  let K := Real.exp ((n : ℝ)/4)
  refine ⟨C*ENNReal.ofReal K,D,ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,hD,
    fun hM p g hg hgRep => ?_⟩
  obtain ⟨f,hf,hLim,hB⟩ := bessel_trace_actual_sphere_jet_approx p g hg hgRep
  have hBound := hT (besselTraceAreaProbability _) K (Real.exp_nonneg _)
    (fun x r hr h₁ => bessel_trace_area_probability_growth hM x hr h₁)
    g hg f hf hLim _ hB
  have hEq : (∫⁻ x in sphere (0 : E (n+2)) 1, ENNReal.ofReal (‖g x‖^2)
      ∂(μHE[n+1] : Measure (E (n+2)))) = ENNReal.ofReal (‖sphereValueL2 n p.val‖^2) := by
    rw [← bessel_trace_sphere_volume_eq, ← sideMeasure_unitSphere, ← bessel_trace_lp_energy]
    exact lintegral_congr_ae ((hgRep.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))).mono
      fun x hx => congrArg (fun z : ℝ => ENNReal.ofReal (‖z‖^2)) hx.symm)
  rw [hEq] at hBound
  have hm : Measurable (fun x : E (n+2) => ENNReal.ofReal (‖g x‖^2)) :=
    (hg.norm.pow (2:ℕ)).measurable.ennreal_ofReal
  rw [← bessel_trace_map_area_probability hM, lintegral_map hm measurable_subtypeVal]
  exact hBound

end YauGap.Spectral
