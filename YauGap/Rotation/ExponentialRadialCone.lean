module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric NormedSpace Real Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Polar integration of a function depending only on the ambient norm, with
exact spherical area normalization. -/
theorem lintegral_norm_eq_radial (n : ℕ) (hn : Module.finrank ℝ E = n + 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : E, f ‖z‖) = (volume : Measure E).toSphere univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * f r := by
  let e := homeomorphUnitSphereProd E
  let μ : Measure E := volume
  let p : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun z ↦ f z.2
  have hp : Measurable p := hf.comp (measurable_subtypeVal.comp measurable_snd)
  have hmp := measurePreserving_homeomorphUnitSphereProd (μ := μ)
  have h := hmp.lintegral_comp hp
  change (∫⁻ z : ({0}ᶜ : Set E), p (e z) ∂μ.comap Subtype.val) =
    (∫⁻ z : sphere (0 : E) 1 × Ioi (0 : ℝ), p z
      ∂μ.toSphere.prod (volumeIoiPow (Module.finrank ℝ E - 1))) at h
  have hvol : μ.restrict ({0}ᶜ : Set E) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by
      simp [ae_iff, μ, measure_singleton])
  have hdim : Module.finrank ℝ E - 1 = n := by omega
  simp_rw [p, e, homeomorphUnitSphereProd_apply_snd_coe, hdim] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl
    (fun z : E ↦ f ‖z‖), hvol] at h
  have hP : Measurable (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f (z.2 : ℝ)) := hp
  rw [h, lintegral_prod _ hP.aemeasurable]
  change (∫⁻ _ : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ), f (r : ℝ)
      ∂volumeIoiPow n ∂μ.toSphere) = _
  have hF : Measurable (fun r : Ioi (0 : ℝ) ↦ f (r : ℝ)) := hf.comp measurable_subtypeVal
  have hW : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ n)) :=
    (continuous_subtypeVal.pow n).measurable.ennreal_ofReal
  rw [lintegral_const, volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hW hF]
  change (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ n) * f (r : ℝ)
      ∂(volume : Measure ℝ).comap Subtype.val) * μ.toSphere univ = _
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦ ENNReal.ofReal (r ^ n) * f r), mul_comm]

/-- A cone in the unit ball has the same angular integration as its sphere section
up to the explicit factor given by integrating the radial power. -/
theorem lintegral_unitBall_angle_eq_toSphere (n : ℕ) (hn : Module.finrank ℝ E = n + 2)
    (y : E) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in ball (0 : E) 1, f (Real.arccos (⟪y, z⟫_ℝ / ‖z‖))) =
      ENNReal.ofReal (1 / ((n : ℝ) + 2)) *
      ∫⁻ x : sphere (0 : E) 1, f (Real.arccos ⟪y, (x : E)⟫_ℝ) ∂(volume : Measure E).toSphere := by
  let e := homeomorphUnitSphereProd E
  let μ : Measure E := volume
  let X := sphere (0 : E) 1
  let R := Ioi (0 : ℝ)
  let fX : X → ℝ≥0∞ := fun x ↦ f (Real.arccos ⟪y, (x : E)⟫_ℝ)
  let rOne : R := ⟨1, zero_lt_one⟩
  let fR : R → ℝ≥0∞ := (Iio rOne).indicator (fun _ ↦ 1)
  let g : E → ℝ≥0∞ := fun z ↦ f (Real.arccos (⟪y, z⟫_ℝ / ‖z‖))
  have hX : Measurable fX := hf.comp (Real.continuous_arccos.comp
    ((continuous_const.inner continuous_subtypeVal))).measurable
  have hR : Measurable fR := measurable_const.indicator measurableSet_Iio
  have hF : Measurable (fun z : X × R ↦ fX z.1 * fR z.2) :=
    (hX.comp measurable_fst).mul (hR.comp measurable_snd)
  have hmp := measurePreserving_homeomorphUnitSphereProd (μ := μ)
  have h := hmp.lintegral_comp hF
  have hdim : Module.finrank ℝ E - 1 = n + 1 := by omega
  change (∫⁻ z : ({0}ᶜ : Set E), fX (e z).1 * fR (e z).2 ∂μ.comap Subtype.val) =
    (∫⁻ z : X × R, fX z.1 * fR z.2
      ∂μ.toSphere.prod (volumeIoiPow (Module.finrank ℝ E - 1))) at h
  rw [hdim] at h
  have hv₀ : μ.restrict ({0}ᶜ : Set E) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by
      simp [ae_iff, μ, measure_singleton])
  have hg (z : ({0}ᶜ : Set E)) :
      fX (e z).1 * fR (e z).2 = (ball (0 : E) 1).indicator g z := by
    have hr : ((e z).2 : ℝ) = ‖(z : E)‖ := homeomorphUnitSphereProd_apply_snd_coe E z
    have hdir : ((e z).1 : E) = ‖(z : E)‖⁻¹ • (z : E) := homeomorphUnitSphereProd_apply_fst_coe E z
    have hlt : (e z).2 ∈ Iio rOne ↔ (z : E) ∈ ball (0 : E) 1 := by
      change ((e z).2 : ℝ) < 1 ↔ _
      rw [hr, mem_ball, dist_zero_right]
    unfold fR
    by_cases hz : (z : E) ∈ ball 0 1
    · rw [indicator_of_mem (hlt.mpr hz), mul_one, indicator_of_mem hz]
      simp [fX, g, hdir, real_inner_smul_right, div_eq_inv_mul]
    · rw [indicator_of_notMem (hlt.not.mpr hz), mul_zero, indicator_of_notMem hz]
  change (∫⁻ z in ball (0 : E) 1, g z ∂μ) = _
  rw [← lintegral_indicator measurableSet_ball, ← hv₀,
    ← lintegral_subtype_comap (measurableSet_singleton _).compl ((ball (0 : E) 1).indicator g)]
  rw [lintegral_congr (fun z ↦ (hg z).symm), h, lintegral_prod_mul hX.aemeasurable hR.aemeasurable]
  unfold fR
  rw [lintegral_indicator_const measurableSet_Iio, one_mul, volumeIoiPow_apply_Iio]
  norm_num [rOne, Nat.cast_add, add_assoc, mul_comm, fX, X, μ]

end

end YauGap.Rotation
