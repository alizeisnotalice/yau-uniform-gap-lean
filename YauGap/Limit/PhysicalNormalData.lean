module

public import YauGap.Limit.RescaledPhysicalData
public import YauGap.Geometry.ReillyScaled
public import YauGap.Extension.Classical

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open MeasureTheory Set Filter Function Metric
open YauGap.Harmonic YauGap.Geometry YauGap.Separation YauGap.Normal YauGap.Regularity

namespace YauGap.Limit

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n → Bool}

/-- A continuous pair of chamber extensions of a smooth input, identified
with the actual variational Dirichlet solutions. -/
structure ActualChamberExtension (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (a : E (n+2) → ℝ) (ha : ContDiff ℝ ∞ a) where
  chambers : Bool → E (n+2) → ℝ
  smooth : ∀ s, ContDiff ℝ ∞ (chambers s)
  rep : ∀ s, ∀ᵐ q ∂sideMeasure (region M c s),
    valueSlot (harmonicSideJet (region M c s) a ha q) = chambers s q

theorem exists_actualChamberExtension (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {a : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) : Nonempty (ActualChamberExtension hM hc a ha) := by
  choose F hF hRep using (Extension.smooth_harmonicSideJet hM hc ha)
  exact ⟨⟨F,hF,hRep⟩⟩

namespace ActualChamberExtension

variable {hM : Hypersurface M} {hc : GlobalSides (wall M) c} {a : E (n+2) → ℝ}
    {ha : ContDiff ℝ ∞ a} (A : ActualChamberExtension hM hc a ha)

def value : E (n+2) → ℝ := glueSphereRegions M c A.chambers

theorem measurable_value : Measurable A.value := by
  unfold value glueSphereRegions
  exact (A.smooth false).continuous.measurable.piecewise (hc.region_measurable hM false)
    (A.smooth true).continuous.measurable

theorem eqOn_chambers (s : Bool) : EqOn (A.chambers s) a M := by
  have h := (radial_sides_of_ae_valueSlot hM hc ha A.smooth A.rep).2.2.2 s
  intro q hq
  have hqS := hM.2.2.1 q hq
  exact (radialExtension_eq_on_unit (A.chambers s) hqS).symm.trans (h hq)

theorem eqOn_value : EqOn A.value a M := by
  classical
  intro q hq
  have hFalse : q ∉ region M c false := fun h => (region_subset M c false h).2 hq
  change glueSphereRegions M c A.chambers q = a q
  rw [glueSphereRegions, piecewise_eq_of_notMem _ _ _ hFalse]
  exact A.eqOn_chambers true hq

theorem same_trace : EqOn (A.chambers false) (A.chambers true) M :=
  A.eqOn_chambers false |>.trans (A.eqOn_chambers true).symm

end ActualChamberExtension

/-- The threshold pairing depends on the trace's actual L² class, for smooth
representatives; this is not an independent Sobolev assumption. -/
theorem thresholdForm_congr_right_surfaceL2 (hM : Hypersurface M)
    {a b d : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
    (he : surfaceL2 hM b hb.continuous = surfaceL2 hM d hd.continuous) :
    thresholdForm M a b = thresholdForm M a d := by
  have hEq := eqOn_of_surfaceL2_eq hM hb.continuous hd.continuous he
  unfold thresholdForm
  rw [← inner_surfaceGradientL2 hM (ha.of_le (by simp)) (hb.of_le (by simp)),
    ← inner_surfaceGradientL2 hM (ha.of_le (by simp)) (hd.of_le (by simp)),
    surfaceGradientL2_congr hM (hb.of_le (by simp)) (hd.of_le (by simp)) hEq,
    ← inner_surfaceL2 hM ha.continuous hb.continuous,
    ← inner_surfaceL2 hM ha.continuous hd.continuous, he]

/-- Construct all physical chamber data used in Section 6.5 from genuine
smooth traces a,b with the actual operator equation N a=(κ/σ)b.
The representatives of the two variational harmonic extensions are given
explicitly, permitting the upstream sampling estimates to use the same
functions, not an independent existential choice. -/
theorem physicalNormalData_of_extensions
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {a b : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (A : ActualChamberExtension hM hc a ha) (B : ActualChamberExtension hM hc b hb)
    {κ σ : ℝ} (hκ : 0 ≤ κ) (hσ : 0 < σ)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous)) :
    ∃ D : SphericalPoissonData n,
      D.interface = M ∧ D.sides = c ∧ D.normalization = σ ∧ D.areaFactor = κ ∧
      D.chambers = A.chambers ∧ D.V = B.value ∧ D.value = A.value ∧
      EqOn D.value a M ∧ EqOn D.V b M ∧
      (∀ᵐ q ∂surfaceMeasure D.interface, D.charge q = (κ/σ) * D.V q) ∧
      σ * (∫ q, D.hessianEnergyDensity q ∂sphereVolume n) =
        2 * (κ * thresholdForm M a b) := by
  classical
  let g : E (n+2) → ℝ := fun q => (κ/σ)*b q
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hb
  have hG : surfaceL2 hM g hg.continuous = (κ/σ) • surfaceL2 hM b hb.continuous :=
    surfaceL2_mul hM hb.continuous (κ/σ)
  have hPairG : IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM g hg.continuous) := hG.symm ▸ hPair
  have hCharge := eqOn_sphereTraceCharge_of_normalPair hM hc ha hg A.smooth A.rep hPairG
  have hN := normalPair_of_ae_valueSlot hM hc ha hg A.smooth A.rep hCharge
  have hGrad : glueSphereRegions M c (roundGradient ∘ A.chambers)
      =ᵐ[sphereVolume n] (sideGradientL2 (unitSphere n) (spherePoissonJet hM (surfaceL2 hM g hg.continuous)).val :
          E (n+2) → E (n+2)) := by
    refine EventuallyEq.trans ?_ hN.2.symm
    have hAE : ∀ᵐ q ∂sphereVolume n, ‖q‖ = 1 :=
      ae_restrict_mem (isCompact_unitSphere n).measurableSet
    filter_upwards [hAE] with q hq
    by_cases hs : q ∈ region M c false
    · simp only [glueSphereRegions,piecewise_eq_of_mem _ _ _ hs,Function.comp_apply]
      exact (gradient_radialExtension_eq_sphereProjectedGradient hq
        ((A.smooth false).differentiable (by simp) q)).symm
    · simp only [glueSphereRegions,piecewise_eq_of_notMem _ _ _ hs,Function.comp_apply]
      exact (gradient_radialExtension_eq_sphereProjectedGradient hq
        ((A.smooth true).differentiable (by simp) q)).symm
  let D : SphericalPoissonData n := ⟨M,c,hM,hc,σ,κ,hσ,hκ,
    surfaceL2 hM g hg.continuous,A.chambers,fun s _ _ => (A.smooth s).contDiffAt,
    A.same_trace,hGrad,B.value,B.measurable_value⟩
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,A.eqOn_value,B.eqOn_value,?_,?_⟩
  · filter_upwards [surfaceL2_ae hM g hg.continuous,
      ae_restrict_mem (μ := (μHE[n] : Measure (E (n+2)))) hM.1.measurableSet] with q hq hqM
    change surfaceL2 hM g hg.continuous q = (κ/σ) * B.value q
    rw [hq,B.eqOn_value hqM]
  · obtain ⟨d,hd,_,hPairD,_,_,hReilly,_⟩ :=
      normalPair_reilly_of_ae_valueSlot hM hc ha A.smooth A.rep
    have he := Normal.Reciprocal.unique (centered hM) (inverseNormal hM) hPairD hPairG
    have hB := thresholdForm_congr_right_surfaceL2 hM ha hd hg he
    change σ * (∫ q, glueSphereRegions M c (sphereHessianSquared ∘ (radialExtension ∘ A.chambers)) q ∂sphereVolume n) =
      2 * (κ * thresholdForm M a b)
    rw [hReilly,hB,thresholdForm_mul_right hM (ha.of_le (by simp)) (hb.of_le (by simp))]
    field_simp [hσ.ne'] <;> ring

/-- In particular an actual pair of smooth normal-related traces always
has the physical fields, with no analytical regularity premise. -/
theorem exists_physicalNormalData
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {a b : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {κ σ : ℝ} (hκ : 0 ≤ κ) (hσ : 0 < σ)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous)) :
    ∃ D : SphericalPoissonData n, D.interface=M ∧ D.sides=c ∧ D.normalization=σ ∧ D.areaFactor=κ ∧
      EqOn D.value a M ∧ EqOn D.V b M ∧
      (∀ᵐ q ∂surfaceMeasure D.interface, D.charge q = (κ/σ) * D.V q) ∧
      σ * (∫ q, D.hessianEnergyDensity q ∂sphereVolume n) =
        2 * (κ * thresholdForm M a b) := by
  obtain ⟨A⟩ := exists_actualChamberExtension hM hc ha
  obtain ⟨B⟩ := exists_actualChamberExtension hM hc hb
  obtain ⟨D,h1,h2,h3,h4,_,_,_,h5,h6,h7,h8⟩ := physicalNormalData_of_extensions hM hc ha hb A B hκ hσ hPair
  exact ⟨D,h1,h2,h3,h4,h5,h6,h7,h8⟩

end YauGap.Limit
