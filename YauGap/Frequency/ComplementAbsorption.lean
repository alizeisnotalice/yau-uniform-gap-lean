module

public import YauGap.Frequency.PhysicalFilters
public import YauGap.Limit.GluedGreenDistribution
public import YauGap.Limit.ChamberLipschitz
public import YauGap.Sampling.LocalSphereAnnulusMass

/-! # The actual complementary low-value potential

This supplies the literal distribution equation for 1-Z in the
region where the true input g is one. The value is that of the same
actual smooth chamber representatives of Z, not an a.e. replacement. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normal Resolvent Limit Harmonic Separation Intrinsic Geometry Hodge Sampling

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n → Bool}

/-- Distributional complement of the actual common-trace potential. -/
theorem one_sub_normalPair_distribution (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c)
    {z b : E (n+2) → ℝ} (hz : ContDiff ℝ ∞ z) (hb : ContDiff ℝ ∞ b)
    (Z : ActualChamberExtension hM hc z hz)
    {κ σ : ℝ} (hκ : 0≤κ) (hσ : 0<σ)
    (hPair : IsNormalPair hM (surfaceL2 hM z hz.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous))
    {φ : E (n+2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ q,(1-Z.value q)*roundLaplacian φ q∂sphereVolume n) =
      σ⁻¹*(∫ q,b q*φ q∂(ENNReal.ofReal κ • surfaceMeasure M)) := by
  have hI : Integrable (fun q=>Z.value q*roundLaplacian φ q) (sphereVolume n) := by
    let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
    have hCont := Z.continuousOn_value.mul (continuous_roundLaplacian hφ).continuousOn
    have h := hCont.integrableOn_compact (μ:=sphereVolume n) (isCompact_unitSphere n)
    change Integrable (fun q=>Z.value q*roundLaplacian φ q) ((sphereVolume n).restrict (unitSphere n)) at h
    simpa only [Absorption.sphereMeasure,unitSphere,
      Measure.restrict_restrict_of_subset Subset.rfl] using h
  simp only [sub_mul,one_mul]
  rw [integral_sub (integrable_sphereVolume_of_continuous (continuous_roundLaplacian hφ)) hI,
    integral_roundLaplacian_zero φ hφ,
    actual_normalPair_distribution_centered hM hc hz hb Z hκ hσ hPair hφ]
  ring

/-- The paper's actual low-value field is a resolvent at parameter
α σ/κ. On a patch where the true smooth input equals one the complementary
potential has exactly the positive absorption charge (1-Z)/(ασ). -/
theorem one_sub_resolvent_local_absorption (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c)
    {g z : E (n+2) → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z)
    (Z : ActualChamberExtension hM hc z hz)
    {κ σ α : ℝ} (hκ : 0<κ) (hσ : 0<σ) (hα : 0<α)
    (hZ : surfaceL2 hM z hz.continuous =
      fullP hM ((α*σ)/κ) (surfaceL2 hM g hg.continuous))
    (U : Set (E (n+2))) (hInput : EqOn g (fun _=>1) (M∩U))
    {φ : E (n+2) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hSupport : tsupport φ∩unitSphere n⊆U) :
    (∫ q,(1-Z.value q)*roundLaplacian φ q∂sphereVolume n)=
      (α*σ)⁻¹*(∫ q,(1-Z.value q)*φ q∂(ENNReal.ofReal κ • surfaceMeasure M)) := by
  have hB : surfaceL2 hM (fun q=>g q-z q) (hg.sub hz).continuous =
      fullR hM ((α*σ)/κ) (surfaceL2 hM g hg.continuous) := by
    rw [surfaceL2_sub hM hg.continuous hz.continuous,hZ]
    exact sub_eq_iff_eq_add.mpr ((full_split hM _ _).symm.trans (add_comm _ _))
  have hp := adjacent_smooth_normal_pair hM hκ (mul_pos hα hσ)
    (surfaceL2 hM g hg.continuous) hz (hg.sub hz) hZ hB
  rw [one_sub_normalPair_distribution hM hc hz (hg.sub hz) Z hκ.le (mul_pos hα hσ) hp hφ]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) hM.1.measurableSet) (ENNReal.ofReal κ)] with q hq
  change (g q-z q)*φ q=(1-Z.value q)*φ q
  by_cases h : q∈tsupport φ
  · rw [hInput ⟨hq,hSupport ⟨h,hM.2.2.1 q hq⟩⟩,Z.eqOn_value hq]
  · have hzφ : φ q = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
    rw [hzφ,mul_zero,mul_zero]

end YauGap.Frequency
