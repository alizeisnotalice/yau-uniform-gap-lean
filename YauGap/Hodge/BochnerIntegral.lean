module

public import YauGap.Hodge.BochnerPointwise
public import YauGap.Hodge.CovariantDerivative
public import YauGap.Hodge.WholeSphereStokes

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- The density of the covariant derivative energy of a spherical one-form. -/
def covariantEnergy (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : ℝ :=
  tensorNormSquared (covariantDerivative V q)

/-- The density of the exterior derivative energy of a spherical one-form. -/
def exteriorEnergy (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : ℝ :=
  alternatingNormSquared (covariantDerivative V q)

private theorem continuousAt_covariantDerivative_component {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hV : ContDiffAt ℝ 2 (radialTangentField V) q) (v w : LocalAmbient n) :
    ContinuousAt (fun y => ⟪v, covariantDerivative V y w⟫_ℝ) q := by
  let D := fun y => fderiv ℝ (radialTangentField V) y w
  have hD : ContinuousAt D q :=
    (ContinuousLinearMap.apply ℝ (LocalAmbient n) w).continuous.continuousAt.comp
      (hV.continuousAt_fderiv (by norm_num))
  have hID : ContinuousAt (fun y : LocalAmbient n => y) q := continuousAt_id
  have hDot : ContinuousAt (fun y => ⟪y, D y⟫_ℝ) q := hID.inner hD
  have hPD : ContinuousAt (fun y => D y - ⟪y, D y⟫_ℝ • y) q :=
    hD.sub (hDot.smul hID)
  exact continuousAt_const.inner hPD

private theorem continuousAt_covariantEnergy {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hV : ContDiffAt ℝ 2 (radialTangentField V) q) :
    ContinuousAt (covariantEnergy V) q := by
  unfold covariantEnergy tensorNormSquared
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (continuousAt_covariantDerivative_component hV (coordinateVector i) (coordinateVector j)).pow 2

private theorem continuousAt_exteriorEnergy {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hV : ContDiffAt ℝ 2 (radialTangentField V) q) :
    ContinuousAt (exteriorEnergy V) q := by
  unfold exteriorEnergy alternatingNormSquared
  refine continuousAt_const.mul (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
  exact ((continuousAt_covariantDerivative_component hV (coordinateVector i) (coordinateVector j)).sub
    (continuousAt_covariantDerivative_component hV (coordinateVector j) (coordinateVector i))).pow 2

/-- Integrated one-form Bochner identity on the actual unit sphere. The exterior
norm uses the two-form convention keyed to orthonormal pairs. -/
theorem integrated_oneForm_bochner {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    let S := sphere (0 : LocalAmbient n) 1
    let W := radialTangentField V
    let μ : Measure (LocalAmbient n) := μHE[n + 1]
    (∫ q in S, covariantEnergy V q ∂μ) + (n : ℝ) * (∫ q in S, ‖W q‖ ^ 2 ∂μ) =
      (∫ q in S, exteriorEnergy V q ∂μ) + ∫ q in S, sphereDivergence W q ^ 2 ∂μ := by
  let S := sphere (0 : LocalAmbient n) 1
  let W := radialTangentField V
  let μ : Measure (LocalAmbient n) := μHE[n + 1]
  have hW (q : LocalAmbient n) (hq : q ≠ 0) : ContDiffAt ℝ ∞ W q :=
    contDiffAt_radialTangentField hq hV.contDiffAt
  have hS (q : LocalAmbient n) (hq : q ∈ S) : ‖q‖ = 1 :=
    by simpa only [S, mem_sphere, dist_zero_right] using hq
  have hNS (q : LocalAmbient n) (hq : q ∈ S) : q ≠ 0 := by
    intro h
    have h1 := hS q hq
    simp [h] at h1
  have hI (f : LocalAmbient n → ℝ) (hf : ∀ q ∈ S, ContinuousAt f q) :
      IntegrableOn f S μ :=
    (show ContinuousOn f S from fun q hq => (hf q hq).continuousWithinAt).integrableOn_of_subset_isCompact
      (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  have hC := hI (covariantEnergy V) (fun q hq =>
    continuousAt_covariantEnergy ((hW q (hNS q hq)).of_le (by simp)))
  have hE := hI (exteriorEnergy V) (fun q hq =>
    continuousAt_exteriorEnergy ((hW q (hNS q hq)).of_le (by simp)))
  have hN := hI (fun q => ‖W q‖ ^ 2) (fun q hq => (hW q (hNS q hq)).continuousAt.norm.pow 2)
  have hD := hI (fun q => sphereDivergence W q ^ 2) (fun q hq =>
    (continuousAt_sphereDivergence_of_contDiffAt ((hW q (hNS q hq)).of_le (by simp))).pow 2)
  have hStokes := integral_sphereDivergence_eq_zero_of_punctured
    (fun q hq => contDiffAt_hodgeBochnerField (hW q hq))
    (fun q hq => inner_hodgeBochnerField_position hq
      ((hW q (fun he => by simp [he] at hq)).differentiableAt (by simp)))
  have hEq : EqOn (sphereDivergence (hodgeBochnerField W))
      (fun q => sphereDivergence W q ^ 2 - covariantEnergy V q + exteriorEnergy V q -
        (n : ℝ) * ‖W q‖ ^ 2) S := by
    intro q hq
    have h := sphereDivergence_hodgeBochnerField (hS q hq) ((hW q (hNS q hq)).of_le (by simp))
    change sphereDivergence (hodgeBochnerField W) q = sphereDivergence W q ^ 2 -
      traceCLM n ((fderiv ℝ W q).comp (fderiv ℝ W q)) - (n : ℝ) * ‖W q‖ ^ 2 at h
    rw [h]
    change _ = sphereDivergence W q ^ 2 - tensorNormSquared (covariantDerivative V q) +
      alternatingNormSquared (covariantDerivative V q) - (n : ℝ) * ‖W q‖ ^ 2
    rw [alternatingNormSquared_eq, trace_covariantDerivative_comp_self]
    ring
  have hSt0 : (∫ q in S, sphereDivergence W q ^ 2 - covariantEnergy V q + exteriorEnergy V q -
      (n : ℝ) * ‖W q‖ ^ 2 ∂μ) = 0 :=
    (setIntegral_congr_fun isClosed_sphere.measurableSet hEq).symm.trans hStokes
  have h1 : (∫ q in S, sphereDivergence W q ^ 2 - covariantEnergy V q + exteriorEnergy V q -
      (n : ℝ) * ‖W q‖ ^ 2 ∂μ) =
      (∫ q in S, sphereDivergence W q ^ 2 - covariantEnergy V q + exteriorEnergy V q ∂μ) -
        (∫ q in S, (n : ℝ) * ‖W q‖ ^ 2 ∂μ) :=
    integral_sub ((hD.sub hC).add hE) (hN.const_mul _)
  have h2 : (∫ q in S, sphereDivergence W q ^ 2 - covariantEnergy V q + exteriorEnergy V q ∂μ) =
      (∫ q in S, sphereDivergence W q ^ 2 - covariantEnergy V q ∂μ) +
        (∫ q in S, exteriorEnergy V q ∂μ) :=
    integral_add (hD.sub hC) hE
  have h3 : (∫ q in S, sphereDivergence W q ^ 2 - covariantEnergy V q ∂μ) =
      (∫ q in S, sphereDivergence W q ^ 2 ∂μ) - (∫ q in S, covariantEnergy V q ∂μ) :=
    integral_sub hD hC
  rw [h1, h2, h3, integral_const_mul] at hSt0
  change (∫ q in S, covariantEnergy V q ∂μ) + (n : ℝ) * (∫ q in S, ‖W q‖ ^ 2 ∂μ) =
      (∫ q in S, exteriorEnergy V q ∂μ) + ∫ q in S, sphereDivergence W q ^ 2 ∂μ
  linarith

/-- For a divergence-free round one-form in positive hypersurface dimension, the
exterior energy controls both the covariant derivative and the zeroth-order norm. -/
theorem hodge_coexact_energy_le {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V)
    (hn : 0 < n) (hDiv : ∀ q ∈ sphere (0 : LocalAmbient n) 1,
      sphereDivergence (radialTangentField V) q = 0) :
    let S := sphere (0 : LocalAmbient n) 1
    let μ : Measure (LocalAmbient n) := μHE[n + 1]
    (∫ q in S, covariantEnergy V q ∂μ) + (∫ q in S, ‖radialTangentField V q‖ ^ 2 ∂μ) ≤
      ∫ q in S, exteriorEnergy V q ∂μ := by
  have h := integrated_oneForm_bochner hV
  dsimp only at h ⊢
  have hZero : (∫ q in sphere 0 1, sphereDivergence (radialTangentField V) q ^ 2 ∂μHE[n + 1]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun q hq => by rw [hDiv q hq]; norm_num
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hNonneg : 0 ≤ ∫ q in sphere 0 1, ‖radialTangentField V q‖ ^ 2 ∂μHE[n + 1] :=
    setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ => sq_nonneg _
  rw [hZero, add_zero] at h
  linarith [mul_le_mul_of_nonneg_right hn' hNonneg]

end

end YauGap.Hodge
