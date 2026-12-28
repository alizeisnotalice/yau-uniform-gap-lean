module

public import YauGap.Harmonic.SpherePoincare
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter
open scoped ContDiff ENNReal MeasureTheory Topology

section Separate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Smooth compactly supported tests identify independently the two densities of a measure
supported on a set and a measure supported on its complement. -/
theorem ae_zero_of_integral_add_separated_measures
    {μ ν : Measure F} {S : Set F} (hμ : ∀ᵐ x ∂μ, x ∉ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    {a b : F → ℝ} (ha : Integrable a μ) (hb : Integrable b ν)
    (htest : ∀ φ : F → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * a x ∂μ) + (∫ x, φ x * b x ∂ν) = 0) :
    (∀ᵐ x ∂μ, a x = 0) ∧ (∀ᵐ x ∂ν, b x = 0) := by
  classical
  let f (x : F) := if x ∈ S then b x else a x
  have hleft : f =ᵐ[μ] a := hμ.mono fun x hx => ite_eq_right hx
  have hright : f =ᵐ[ν] b := hν.mono fun x hx => ite_eq_left hx
  have hfμ := ha.congr hleft.symm
  have hfν := hb.congr hright.symm
  have hzero := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hfμ.add_measure hfν).locallyIntegrable (by
      intro φ hφ hcs
      obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hcs
      have hiμ := hfμ.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all μ hC)
      have hiν := hfν.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all ν hC)
      simp only [smul_eq_mul]
      rw [integral_add_measure hiμ hiν,
        integral_congr_ae (hleft.mono fun x hx => congrArg (φ x * ·) hx),
        integral_congr_ae (hright.mono fun x hx => congrArg (φ x * ·) hx)]
      exact htest φ hφ hcs)
  have h := ae_add_measure_iff.mp hzero
  exact ⟨hleft.symm.trans h.1, hright.symm.trans h.2⟩

end Separate

open Harmonic

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The actual Hausdorff area and spherical volume live on disjoint measurable parts. -/
theorem sphereVolume_interface_null (hM : Hypersurface M) : sphereVolume n M = 0 := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hFin : (μHE[n] : Measure (E (n + 2))) M ≠ ⊤ := by
    simpa [surfaceMeasure] using (measure_lt_top (surfaceMeasure M) univ).ne
  have hz := (Measure.euclideanHausdorffMeasure_zero_or_top (Nat.lt_succ_self n) M).resolve_right hFin
  change ((μHE[n + 1] : Measure (E (n + 2))).restrict (unitSphere n)) M = 0
  rw [Measure.restrict_apply hM.1.measurableSet]
  exact measure_mono_null inter_subset_left hz

theorem sphereVolume_restrict_compl_interface (hM : Hypersurface M) :
    (sphereVolume n).restrict Mᶜ = sphereVolume n :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using sphereVolume_interface_null hM))

/-- Area and volume source terms in a spherical Poisson formula are separately determined
by their pairings against ambient smooth tests. -/
theorem ae_sources_eq_of_spherePoisson_tests (hM : Hypersurface M)
    {a b A B : E (n + 2) → ℝ}
    (ha : Integrable a (sphereVolume n)) (hA : Integrable A (sphereVolume n))
    (hb : Integrable b (surfaceMeasure M)) (hB : Integrable B (surfaceMeasure M))
    (htest : ∀ φ : E (n + 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * a x ∂sphereVolume n) + (∫ x, φ x * b x ∂surfaceMeasure M) =
      (∫ x, φ x * A x ∂sphereVolume n) + (∫ x, φ x * B x ∂surfaceMeasure M)) :
    a =ᵐ[sphereVolume n] A ∧ b =ᵐ[surfaceMeasure M] B := by
  have hVol : ∀ᵐ x ∂sphereVolume n, x ∉ M :=
    ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using sphereVolume_interface_null hM)
  have hArea : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  obtain ⟨h₁, h₂⟩ :=
    ae_zero_of_integral_add_separated_measures hVol hArea (ha.sub hA) (hb.sub hB) (by
      intro φ hφ hcs
      obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hcs
      simp only [Pi.sub_apply, mul_sub]
      rw [integral_sub (ha.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hC))
          (hA.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)),
        integral_sub (hb.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hC))
          (hB.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hC))]
      linarith [htest φ hφ hcs])
  exact ⟨h₁.mono fun _ hx => sub_eq_zero.mp hx, h₂.mono fun _ hx => sub_eq_zero.mp hx⟩

/-- On a relative open part of the sphere, continuity promotes a volume almost
everywhere equality to a pointwise identity. -/
theorem eqOn_sphereOpen_of_ae_eq {O : Set (E (n + 2))} (hO : IsOpen O)
    {f g : E (n + 2) → ℝ}
    (hf : ∀ x ∈ unitSphere n ∩ O, ContinuousAt f x)
    (hg : ∀ x ∈ unitSphere n ∩ O, ContinuousAt g x)
    (he : ∀ᵐ x ∂sphereVolume n, x ∈ O → f x = g x) :
    EqOn f g (unitSphere n ∩ O) := by
  intro p hp
  by_contra hpne
  have hne : {x | f x ≠ g x} ∈ 𝓝 p := by
    have hO₀ : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hp₀ : f p - g p ∈ ({0}ᶜ : Set ℝ) := sub_ne_zero.mpr hpne
    simpa only [preimage, mem_compl_iff, mem_singleton_iff, Pi.sub_apply, sub_ne_zero] using
      ((hf p hp).sub (hg p hp)).preimage_mem_nhds (hO₀.mem_nhds hp₀)
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hO.mem_nhds hp.2) hne)
  have hbad : sphereVolume n {x | ¬ (x ∈ O → f x = g x)} = 0 := ae_iff.1 he
  have hV₀ : sphereVolume n V = 0 := by
    refine measure_mono_null ?_ hbad
    intro x hx heq
    exact (hV hx).2 (heq (hV hx).1)
  exact (sphereVolume_pos_of_mem_open hVo hp.1 hpV).ne' hV₀

end YauGap.Limit
