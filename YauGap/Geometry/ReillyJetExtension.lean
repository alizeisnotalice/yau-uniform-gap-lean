module

public import YauGap.Geometry.ReillySideJet
public import YauGap.Limit.PoissonJet
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set
open YauGap.Harmonic YauGap.Limit YauGap.Regularity

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {D : Set (LocalAmbient n)}

theorem memLp_sideJet_indicator (hD : MeasurableSet D) (p : SideJetSpace D) :
    MemLp (D.indicator p) 2 (sideMeasure (unitSphere n)) := by
  rw [sideMeasure_unitSphere, memLp_indicator_iff_restrict hD.nullMeasurableSet]
  exact Lp.memLp p

/-- Extension by zero from a side's volume jet space into the sphere-volume jet space. -/
def extendSideJet (hD : MeasurableSet D) : SideJetSpace D →ₗᵢ[ℝ] SphereJet n :=
  { toFun := fun p => (memLp_sideJet_indicator hD p).toLp (D.indicator p)
    map_add' := by
      intro p q
      apply Lp.ext
      have hAe : ∀ᵐ q₀ ∂sideMeasure (unitSphere n), q₀ ∈ D →
          (p + q) q₀ = p q₀ + q q₀ := by
        rw [sideMeasure_unitSphere]
        exact (ae_restrict_iff' hD).mp (Lp.coeFn_add p q)
      filter_upwards [hAe, Lp.coeFn_add ((memLp_sideJet_indicator hD p).toLp (D.indicator p))
        ((memLp_sideJet_indicator hD q).toLp (D.indicator q)),
        (memLp_sideJet_indicator hD p).coeFn_toLp, (memLp_sideJet_indicator hD q).coeFn_toLp,
        (memLp_sideJet_indicator hD (p + q)).coeFn_toLp] with x hOrig hAdd hp hq hpq
      rw [hAdd, Pi.add_apply, hp, hq, hpq]
      by_cases hx : x ∈ D
      · simpa only [indicator_of_mem hx] using hOrig hx
      · simp [indicator_of_notMem hx]
    map_smul' := by
      intro k p
      apply Lp.ext
      have hAe : ∀ᵐ q₀ ∂sideMeasure (unitSphere n), q₀ ∈ D →
          (k • p) q₀ = k • p q₀ := by
        rw [sideMeasure_unitSphere]
        exact (ae_restrict_iff' hD).mp (Lp.coeFn_smul k p)
      filter_upwards [hAe, Lp.coeFn_smul k ((memLp_sideJet_indicator hD p).toLp (D.indicator p)),
        (memLp_sideJet_indicator hD p).coeFn_toLp, (memLp_sideJet_indicator hD (k • p)).coeFn_toLp]
        with x hOrig hNew hp hkp
      simp only [RingHom.id_apply]
      rw [hNew, Pi.smul_apply, hp, hkp]
      by_cases hx : x ∈ D
      · simpa only [indicator_of_mem hx, Pi.smul_apply] using hOrig hx
      · simp [indicator_of_notMem hx]
    norm_map' := by
      intro p
      change ‖(memLp_sideJet_indicator hD p).toLp (D.indicator p)‖ = ‖p‖
      rw [Lp.norm_toLp, sideMeasure_unitSphere,
        eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet, Lp.norm_def] }

theorem extendSideJet_ae (hD : MeasurableSet D) (p : SideJetSpace D) :
    (extendSideJet hD p : LocalAmbient n → Jet (n + 2)) =ᵐ[sideMeasure (unitSphere n)] D.indicator p :=
  (memLp_sideJet_indicator hD p).coeFn_toLp

/-- Supported smooth generators are unaltered by restriction and extension by zero. -/
theorem extendSideJet_sideJetL2 (hD : MeasurableSet D)
    {f : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) (hSupp : sideSupported D f) :
    extendSideJet hD (sideJetL2 D f hf) = sideJetL2 (unitSphere n) f hf := by
  apply Lp.ext
  have hAe : ∀ᵐ q ∂sideMeasure (unitSphere n), q ∈ D → sideJetL2 D f hf q = roundJet f q := by
    rw [sideMeasure_unitSphere]
    exact (ae_restrict_iff' hD).mp (sideJetL2_ae (D := D) f hf)
  have hMem : ∀ᵐ q ∂sideMeasure (unitSphere n), q ∈ unitSphere n :=
    ae_restrict_mem (isCompact_unitSphere n).measurableSet
  filter_upwards [extendSideJet_ae hD (sideJetL2 D f hf), sideJetL2_ae (D := unitSphere n) f hf, hAe, hMem]
    with q hExt hJet hRep hS
  rw [hExt, hJet]
  by_cases hq : q ∈ D
  · rw [indicator_of_mem hq, hRep hq]
  · have hqSupp : q ∉ tsupport f := fun h => hq (hSupp ⟨h, hS⟩)
    rw [indicator_of_notMem hq, roundJet, image_eq_zero_of_notMem_tsupport hqSupp,
      roundGradient_eq_zero_of_notMem_tsupport hqSupp]
    rfl

end

end YauGap.Geometry
