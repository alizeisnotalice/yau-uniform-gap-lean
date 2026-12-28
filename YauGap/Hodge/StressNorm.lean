module

public import YauGap.Hodge.HessianNorm
public import YauGap.Hodge.GradientJetEstimate

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

theorem abs_integral_inner_le_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure X}
    {u v : X → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, ⟪u x,v x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x, ‖u x‖^2 ∂μ)*Real.sqrt (∫ x, ‖v x‖^2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp u (ENNReal.ofReal 2) μ by simpa using hu)
    (show MemLp v (ENNReal.ofReal 2) μ by simpa using hv)
  have h₁ := norm_integral_le_of_norm_le (f := fun x => ⟪u x,v x⟫_ℝ) (hu.norm.integrable_mul hv.norm)
    (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs,Pi.mul_apply] using abs_real_inner_le_norm (u x) (v x))
  exact (by simpa only [Real.norm_eq_abs,Pi.mul_apply] using h₁ : |∫ x, ⟪u x,v x⟫_ℝ ∂μ| ≤ ∫ x,‖u x‖*‖v x‖ ∂μ).trans
    (by simpa only [← Real.sqrt_eq_rpow,Real.rpow_two] using h)

/-- The covariant coordinates are continuous at every point where the radial
tangent field is smooth. This local version covers the chamber fields. -/
theorem continuousAt_covariantCoordinates_local {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hV : ContDiffAt ℝ ∞ (radialTangentField V) q) :
    ContinuousAt (fun y => covariantCoordinates (covariantDerivative V y)) q := by
  have hLp : Continuous (WithLp.toLp 2 :
      (Fin (n+2) × Fin (n+2) → ℝ) → CovariantTensor n) :=
    PiLp.continuous_toLp 2 (fun _ => ℝ)
  apply hLp.continuousAt.comp
  apply continuousAt_pi.mpr
  intro ij
  let D := fun y => fderiv ℝ (radialTangentField V) y (coordinateVector ij.2)
  have hD : ContinuousAt D q := (hV.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hID : ContinuousAt (fun y : LocalAmbient n => y) q := continuousAt_id
  have hDot : ContinuousAt (fun y => ⟪y,D y⟫_ℝ) q := hID.inner hD
  have hP : ContinuousAt (fun y => D y-⟪y,D y⟫_ℝ • y) q := hD.sub (hDot.smul hID)
  have hC : ContinuousAt (fun _ : LocalAmbient n => coordinateVector ij.1) q := continuousAt_const
  exact hC.inner hP

theorem memLp_glueSphereRegions {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {A : Bool → LocalAmbient n → F}
    (hA : ∀ s, ContinuousOn (A s) (closure (region M c s))) :
    MemLp (glueSphereRegions M c A) 2
      ((μHE[n+1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M)) := by
  have hi := integrableOn_glueSphereRegions hM hc hA
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  have hnorm := integrableOn_glueSphereRegions hM hc (fun s => (hA s).norm.pow 2)
  refine hnorm.congr ?_
  filter_upwards [ae_restrict_mem (μ := (μHE[n+1] : Measure (LocalAmbient n)))
    (isClosed_sphere.measurableSet.diff hM.1.measurableSet)] with q hq
  have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
  have hOne (s : Bool) (hs : q ∈ region M c s) :
      glueSphereRegions M c (fun s => (fun x => ‖A s x‖)^2) q=‖glueSphereRegions M c A q‖^2 := by
    rw [eqOn_glueSphereRegions (fun s => (fun x => ‖A s x‖)^2) s hs,eqOn_glueSphereRegions A s hs]
    rfl
  exact hq'.elim (hOne false) (hOne true)

/-- The covariance norm is exactly the derivative component of the actual
round one-form H¹ jet. -/
theorem test_covariantEnergy_l2_le {V : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) :
    (∫ q, covariantEnergy V q ∂sphereVolume n) ≤ ‖oneFormJetL2 V hV‖^2 := by
  have hI := (memLp_two_iff_integrable_sq_norm (memLp_oneFormJetRep hV).aestronglyMeasurable).mp
    (memLp_oneFormJetRep hV)
  have hI' := hI.congr (Eventually.of_forall (oneFormJetRep_norm_sq V))
  have hI₁ : Integrable (fun q => ‖radialTangentField V q‖^2) (sphereVolume n) := by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt (fun q hq => by
      have hq₁ : ‖q‖=1 := by simpa only [mem_sphere,dist_zero_right] using hq
      have hq₀ : q ≠ 0 := by intro h; simp [h] at hq₁
      exact (contDiffAt_radialTangentField hq₀ (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).continuousAt.norm.pow 2)
  have hI₂ : Integrable (covariantEnergy V) (sphereVolume n) :=
    (hI'.sub hI₁).congr (Eventually.of_forall fun q => by
      change ‖radialTangentField V q‖^2+covariantEnergy V q-‖radialTangentField V q‖^2=_
      ring)
  rw [oneFormJetL2_norm_sq hV,integral_add hI₁ hI₂]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

end

end YauGap.Hodge
