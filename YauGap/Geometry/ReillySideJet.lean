module

public import YauGap.Geometry.ReillyClosedSphereStokes
public import YauGap.Geometry.ReillyRegionStokes
public import YauGap.Harmonic.SideLift
public import YauGap.Regularity.Coefficients
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Harmonic YauGap.Regularity

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {D : Set (LocalAmbient n)}

theorem unitSphere_eq_sphere : unitSphere n = sphere (0 : LocalAmbient n) 1 := by
  ext q
  simp [unitSphere]

theorem sideMeasure_eq_restrict (hD : D ⊆ sphere 0 1) :
    sideMeasure D = (μHE[n + 1] : Measure (LocalAmbient n)).restrict D := by
  unfold sideMeasure sphereVolume Absorption.sphereMeasure
  rw [Measure.restrict_restrict_of_subset]
  intro q hq
  simpa only [mem_ofPred_eq, mem_sphere, dist_zero_right] using hD hq

def sphereJetTest (Y Z : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    Jet (n + 2) :=
  WithLp.toLp 2 (sphereDivergence Y q, Z q)

private theorem continuous_sphereJetTest {Y Z : LocalAmbient n → LocalAmbient n}
    (hY : ContDiff ℝ ∞ Y) (hZ : Continuous Z) : Continuous (sphereJetTest Y Z) := by
  apply (WithLp.prod_continuous_toLp 2 ℝ (LocalAmbient n)).comp
  refine (continuous_iff_continuousAt.mpr fun q => ?_).prodMk hZ
  exact continuousAt_sphereDivergence_of_contDiffAt (hY.contDiffAt.of_le (by simp))

theorem memLp_sphereJetTest {Y Z : LocalAmbient n → LocalAmbient n}
    (hY : ContDiff ℝ ∞ Y) (hZ : Continuous Z) : MemLp (sphereJetTest Y Z) 2 (sideMeasure D) :=
  (memLp_two_iff_integrable_sq_norm (continuous_sphereJetTest hY hZ).aestronglyMeasurable).2
    (integrable_sphereVolume_of_continuous ((continuous_sphereJetTest hY hZ).norm.pow 2)).integrableOn

def sphereJetPairing (D : Set (LocalAmbient n))
    {Y Z : LocalAmbient n → LocalAmbient n} (hY : ContDiff ℝ ∞ Y) (hZ : Continuous Z) :
    SideJetSpace D →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_sphereJetTest (D := D) hY hZ).toLp (sphereJetTest Y Z))

private theorem sphereJetPairing_apply {Y Z : LocalAmbient n → LocalAmbient n}
    (hY : ContDiff ℝ ∞ Y) (hZ : Continuous Z) (p : SideJetSpace D) :
    sphereJetPairing D hY hZ p =
      ∫ q, ⟪sphereJetTest Y Z q, p q⟫_ℝ ∂sideMeasure D := by
  change ⟪(memLp_sphereJetTest (D := D) hY hZ).toLp (sphereJetTest Y Z), p⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_sphereJetTest (D := D) hY hZ).coeFn_toLp] with q hq
  rw [hq]

theorem sphereJetPairing_smooth {Y Z : LocalAmbient n → LocalAmbient n}
    (hY : ContDiff ℝ ∞ Y) (hZ : Continuous Z)
    (hTan : ∀ q, ‖q‖ = 1 → ⟪q, Y q⟫_ℝ = 0)
    (hDiff : ∀ q, ‖q‖ = 1 → ∀ v : LocalAmbient n, ⟪q, v⟫_ℝ = 0 →
      ⟪Z q, v⟫_ℝ = ⟪Y q, v⟫_ℝ)
    (hD : D ⊆ sphere 0 1) {f : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) :
    sphereJetPairing D hY hZ (sideJetL2 D f hf) =
      ∫ q in D, sphereDivergence (fun x => f x • Y x) q ∂μHE[n + 1] := by
  rw [sphereJetPairing_apply, ← sideMeasure_eq_restrict hD]
  apply integral_congr_ae
  have hS : ∀ᵐ q ∂sideMeasure D, q ∈ sphere (0 : LocalAmbient n) 1 := by
    change ∀ᵐ q ∂(sphereVolume n).restrict D, q ∈ sphere (0 : LocalAmbient n) 1
    apply ae_restrict_of_ae
    change ∀ᵐ q ∂(μHE[n + 1] : Measure (LocalAmbient n)).restrict {q | ‖q‖ = 1}, q ∈ sphere 0 1
    have hSphere : {q : LocalAmbient n | ‖q‖ = 1} = sphere 0 1 := unitSphere_eq_sphere
    rw [hSphere]
    exact ae_restrict_mem isClosed_sphere.measurableSet
  filter_upwards [sideJetL2_ae (D := D) f hf, hS] with q hp hq
  have hNorm : ‖q‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hq
  have hqt := hTan q hNorm
  rw [hp, sphereDivergence_smul (hY.differentiable (by simp) q)
    (hf.differentiable (by simp) q) ((real_inner_comm _ _).trans hqt),
    ← inner_roundGradient_of_tangent f hqt, WithLp.prod_inner_apply]
  change ⟪sphereDivergence Y q, f q⟫_ℝ + ⟪Z q, roundGradient f q⟫_ℝ = _
  have hT : ⟪q, roundGradient f q⟫_ℝ = 0 := inner_sphereProjectedGradient_position hNorm
  rw [Real.inner_apply, hDiff q hNorm (roundGradient f q) hT,
    real_inner_comm (Y q), mul_comm (sphereDivergence Y q)]

private theorem contDiff_roundProjection_const (v : LocalAmbient n) :
    ContDiff ℝ ∞ (fun q => roundProjection q v) := by
  unfold roundProjection
  exact contDiff_const.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id)

private theorem inner_roundProjection_position (q v : LocalAmbient n) (hq : ‖q‖ = 1) :
    ⟪q, roundProjection q v⟫_ℝ = 0 := by
  rw [roundProjection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hq, one_pow, mul_one, real_inner_comm q v, sub_self]

private theorem sphereJetPairing_localTest {O : Set (LocalAmbient n)}
    (hD : D = sphere 0 1 ∩ O) {g : LocalAmbient n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hSupp : tsupport g ⊆ O) (v : LocalAmbient n)
    {f : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) :
    sphereJetPairing D (hg.smul (contDiff_roundProjection_const v))
      (hg.continuous.smul (continuous_const (y := v))) (sideJetL2 D f hf) = 0 := by
  let Y := fun q => g q • roundProjection q v
  let Z := fun q => g q • v
  have hY : ContDiff ℝ ∞ Y := hg.smul (contDiff_roundProjection_const v)
  have hZ : Continuous Z := hg.continuous.smul continuous_const
  have hTan q (hq : ‖q‖ = 1) : ⟪q, Y q⟫_ℝ = 0 := by
    simp only [Y, real_inner_smul_right, inner_roundProjection_position q v hq, mul_zero]
  have hDiff q (_ : ‖q‖ = 1) w (hw : ⟪q, w⟫_ℝ = 0) : ⟪Z q, w⟫_ℝ = ⟪Y q, w⟫_ℝ := by
    simp [Y, Z, roundProjection, inner_sub_left, real_inner_smul_left, hw]
  let W := fun q => f q • Y q
  have hW : ContDiff ℝ ∞ W := hf.smul hY
  have hWt q (hq : ‖q‖ = 1) : ⟪q, W q⟫_ℝ = 0 := by simp [W, real_inner_smul_right, hTan q hq]
  have hSub : D ⊆ sphere (0 : LocalAmbient n) 1 := hD.symm ▸ inter_subset_left
  rw [sphereJetPairing_smooth hY hZ hTan hDiff hSub hf]
  change (∫ q in D, sphereDivergence W q ∂μHE[n + 1]) = 0
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_sphere.measurableSet hSub]
  · exact integral_sphereDivergence_eq_zero hW hWt
  · intro q hq
    have hqO : q ∉ O := by
      intro h
      apply hq.2
      rw [hD]
      exact ⟨hq.1, h⟩
    have hg0 : g =ᶠ[𝓝 q] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hqO (hSupp h))
    apply sphereDivergence_eq_zero_of_eventually_zero
    filter_upwards [hg0] with y hy
    simp [W, Y, hy]

theorem sphereJetPairing_limit {Y Z : LocalAmbient n → LocalAmbient n}
    (hY : ContDiff ℝ ∞ Y) (hZ : Continuous Z) {s : ℕ → LocalAmbient n → ℝ}
    {hs : ∀ j, ContDiff ℝ ∞ (s j)} {p : SideJetSpace D}
    (hp : Tendsto (fun j => sideJetL2 D (s j) (hs j)) atTop (𝓝 p))
    {L : ℝ} (hL : ∀ j, sphereJetPairing D hY hZ (sideJetL2 D (s j) (hs j)) = L) :
    sphereJetPairing D hY hZ p = L := by
  refine tendsto_nhds_unique (((sphereJetPairing D hY hZ).continuous.tendsto p).comp hp) ?_
  exact tendsto_const_nhds.congr (fun j => (hL j).symm)

private theorem integrable_derivativeSlot (i : Fin (n + 2)) (p : SideJetSpace D) :
    Integrable (fun q => derivativeSlot i (p q)) (sideMeasure D) := by
  let := finite_sideMeasure D
  exact ((derivativeSlot i).comp_memLp' (Lp.memLp p)).integrable (by norm_num)

/-- A smooth scalar representative of an element of the closed spherical jet graph
also represents its full jet. -/
theorem sideJet_eq_of_ae_valueSlot {O : Set (LocalAmbient n)} (hO : IsOpen O)
    (hD : D = sphere 0 1 ∩ O) {s : ℕ → LocalAmbient n → ℝ}
    {hs : ∀ j, ContDiff ℝ ∞ (s j)} {p : SideJetSpace D}
    (hp : Tendsto (fun j => sideJetL2 D (s j) (hs j)) atTop (𝓝 p))
    {F : LocalAmbient n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hValue : ∀ᵐ q ∂sideMeasure D, valueSlot (p q) = F q) :
    p = sideJetL2 D F hF := by
  let r := p - sideJetL2 D F hF
  have hVal0 : ∀ᵐ q ∂sideMeasure D, valueSlot (r q) = 0 := by
    filter_upwards [hValue, sideJetL2_ae (D := D) F hF, Lp.coeFn_sub p (sideJetL2 D F hF)]
      with q hq hFq hr
    rw [show r q = p q - sideJetL2 D F hF q from hr, map_sub, hq, hFq]
    exact sub_self (F q)
  have hLoc : ∀ᵐ q ∂sideMeasure D, q ∈ D := by
    unfold sideMeasure
    exact ae_restrict_mem (hD.symm ▸ isClosed_sphere.measurableSet.inter hO.measurableSet)
  have hSlot (i : Fin (n + 2)) : ∀ᵐ q ∂sideMeasure D, derivativeSlot i (r q) = 0 := by
    have hTests (g : LocalAmbient n → ℝ) (hg : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
        (hSupp : tsupport g ⊆ O) : (∫ q, g q • derivativeSlot i (r q) ∂sideMeasure D) = 0 := by
      let v := coordinateVector i
      let Y := fun q => g q • roundProjection q v
      let Z := fun q => g q • v
      have hY : ContDiff ℝ ∞ Y := hg.smul (contDiff_roundProjection_const v)
      have hZ : Continuous Z := hg.continuous.smul continuous_const
      have hPair0 : sphereJetPairing D hY hZ r = 0 := by
        rw [map_sub, sphereJetPairing_limit hY hZ hp (fun j =>
          sphereJetPairing_localTest hD hg hSupp v (hs j)),
          sphereJetPairing_localTest hD hg hSupp v hF, sub_zero]
      rw [sphereJetPairing_apply] at hPair0
      refine (integral_congr_ae ?_).trans hPair0
      filter_upwards [hVal0] with q h0
      rw [WithLp.prod_inner_apply]
      change g q • ⟪v, (WithLp.ofLp (r q)).2⟫_ℝ =
        ⟪sphereDivergence Y q, valueSlot (r q)⟫_ℝ + ⟪g q • v, (WithLp.ofLp (r q)).2⟫_ℝ
      rw [h0, inner_zero_right, zero_add, real_inner_smul_left, smul_eq_mul]
    let := finite_sideMeasure D
    have hi := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((integrable_derivativeSlot i r).locallyIntegrable.locallyIntegrableOn O) hTests
    filter_upwards [hi, hLoc] with q hq hqD
    exact hq ((hD ▸ hqD).2)
  have hSlots : ∀ᵐ q ∂sideMeasure D, ∀ i, derivativeSlot i (r q) = 0 :=
    ae_all_iff.mpr hSlot
  apply sub_eq_zero.mp
  apply Lp.ext
  filter_upwards [hVal0, hSlots, Lp.coeFn_zero (Regularity.Jet (n + 2)) 2 (sideMeasure D)]
    with q hval hder hzero
  rw [hzero]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact hval
  · apply WithLp.ofLp_injective
    funext i
    have hi := hder i
    change ⟪coordinateVector i, (WithLp.ofLp (r q)).2⟫_ℝ = 0 at hi
    change (WithLp.ofLp (WithLp.ofLp (r q)).2) i = 0
    simpa only [coordinateVector, EuclideanSpace.basisFun_inner] using hi

end

end YauGap.Geometry
