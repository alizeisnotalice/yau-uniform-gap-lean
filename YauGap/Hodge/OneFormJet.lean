module

public import YauGap.Hodge.SmoothApproximation

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

abbrev CovariantTensor (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2) × Fin (n + 2))

abbrev OneFormJet (n : ℕ) := WithLp 2 (LocalAmbient n × CovariantTensor n)

/-- Ambient coefficients of a covariant tensor in the canonical orthonormal frame. -/
def covariantCoordinates (T : LocalAmbient n →L[ℝ] LocalAmbient n) : CovariantTensor n :=
  WithLp.toLp 2 (fun ij => ⟪coordinateVector ij.1, T (coordinateVector ij.2)⟫_ℝ)

theorem covariantCoordinates_norm_sq (T : LocalAmbient n →L[ℝ] LocalAmbient n) :
    ‖covariantCoordinates T‖ ^ 2 = tensorNormSquared T := by
  rw [EuclideanSpace.real_norm_sq_eq, tensorNormSquared]
  exact Fintype.sum_prod_type _

/-- The value and actual covariant first derivative of the round tangent field. -/
def oneFormJetRep (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : OneFormJet n :=
  WithLp.toLp 2 (radialTangentField V q, covariantCoordinates (covariantDerivative V q))

theorem oneFormJetRep_norm_sq (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    ‖oneFormJetRep V q‖ ^ 2 = ‖radialTangentField V q‖ ^ 2 + covariantEnergy V q := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖radialTangentField V q‖ ^ 2 + ‖covariantCoordinates (covariantDerivative V q)‖ ^ 2 = _
  rw [covariantCoordinates_norm_sq, covariantEnergy]

private theorem continuousAt_covariantCoordinates {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : q ≠ 0) (hV : ContDiff ℝ ∞ V) :
    ContinuousAt (fun y => covariantCoordinates (covariantDerivative V y)) q := by
  have hW := contDiffAt_radialTangentField hq (hV.contDiffAt : ContDiffAt ℝ ∞ V _)
  have hLp : Continuous (WithLp.toLp 2 :
      (Fin (n + 2) × Fin (n + 2) → ℝ) → CovariantTensor n) :=
    PiLp.continuous_toLp 2 (fun _ => ℝ)
  apply hLp.continuousAt.comp
  apply continuousAt_pi.mpr
  intro ij
  let D := fun y => fderiv ℝ (radialTangentField V) y (coordinateVector ij.2)
  have hD : ContinuousAt D q :=
    (hW.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hID : ContinuousAt (fun y : LocalAmbient n => y) q := continuousAt_id
  have hDot : ContinuousAt (fun y => ⟪y, D y⟫_ℝ) q := hID.inner hD
  have hP : ContinuousAt (fun y => D y - ⟪y, D y⟫_ℝ • y) q := hD.sub (hDot.smul hID)
  have hC : ContinuousAt (fun _ : LocalAmbient n => coordinateVector ij.1) q := continuousAt_const
  exact hC.inner hP

theorem continuousOn_oneFormJetRep {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    ContinuousOn (oneFormJetRep V) (sphere 0 1) := by
  intro q hq
  have hq1 : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq1
  apply ContinuousAt.continuousWithinAt
  apply (WithLp.prod_continuous_toLp 2 (LocalAmbient n) (CovariantTensor n)).continuousAt.comp
  exact (contDiffAt_radialTangentField hq0 (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).continuousAt.prodMk
    (continuousAt_covariantCoordinates hq0 hV)

/-- The Hilbert volume space of value-and-derivative jets. -/
abbrev OneFormJetL2 (n : ℕ) := Lp (OneFormJet n) 2 (sphereVolume n)

theorem memLp_oneFormJetRep {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    MemLp (oneFormJetRep V) 2 (sphereVolume n) := by
  have hμ : sphereVolume n = (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) := by
    have he := map_roundVolume n
    rw [roundVolume, map_comap_subtypeVal isClosed_sphere.measurableSet] at he
    exact he.symm
  rw [hμ]
  apply (memLp_two_iff_integrable_sq_norm
    ((continuousOn_oneFormJetRep hV).aestronglyMeasurable isClosed_sphere.measurableSet)).mpr
  exact ((continuousOn_oneFormJetRep hV).norm.pow 2).integrableOn_of_subset_isCompact
    (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top

def oneFormJetL2 (V : LocalAmbient n → LocalAmbient n) (hV : ContDiff ℝ ∞ V) : OneFormJetL2 n :=
  (memLp_oneFormJetRep hV).toLp (oneFormJetRep V)

theorem oneFormJetL2_ae {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    (oneFormJetL2 V hV : LocalAmbient n → OneFormJet n) =ᵐ[sphereVolume n] oneFormJetRep V :=
  (memLp_oneFormJetRep hV).coeFn_toLp

theorem oneFormJetL2_sub {V W : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    oneFormJetL2 (fun q => V q - W q) (hV.sub hW) = oneFormJetL2 V hV - oneFormJetL2 W hW := by
  apply Lp.ext
  have hμ : sphereVolume n = (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) := by
    have he := map_roundVolume n
    rw [roundVolume, map_comap_subtypeVal isClosed_sphere.measurableSet] at he
    exact he.symm
  have hS : ∀ᵐ q ∂sphereVolume n, q ∈ sphere (0 : LocalAmbient n) 1 := by
    rw [hμ]
    exact ae_restrict_mem isClosed_sphere.measurableSet
  filter_upwards [oneFormJetL2_ae (hV.sub hW), oneFormJetL2_ae hV, oneFormJetL2_ae hW,
    Lp.coeFn_sub (oneFormJetL2 V hV) (oneFormJetL2 W hW), hS] with q hVW hVq hWq hSub hq
  rw [hVW, hSub, Pi.sub_apply, hVq, hWq, oneFormJetRep, oneFormJetRep, oneFormJetRep, ← WithLp.toLp_sub]
  have hq1 : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq1
  apply congrArg (WithLp.toLp 2)
  rw [Prod.mk_sub_mk, radialTangentField_sub, covariantDerivative_sub hq0 hV hW]
  congr 1
  unfold covariantCoordinates
  rw [← WithLp.toLp_sub]
  apply congrArg (WithLp.toLp 2)
  funext ij
  change ⟪coordinateVector ij.1, covariantDerivative V q (coordinateVector ij.2) -
    covariantDerivative W q (coordinateVector ij.2)⟫_ℝ = _
  rw [inner_sub_right]
  rfl

theorem oneFormJetL2_norm_sq {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    ‖oneFormJetL2 V hV‖ ^ 2 =
      ∫ q, ‖radialTangentField V q‖ ^ 2 + covariantEnergy V q ∂sphereVolume n := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneFormJetL2_ae hV] with q hq
  rw [hq, real_inner_self_eq_norm_sq, oneFormJetRep_norm_sq]

end

end YauGap.Hodge
