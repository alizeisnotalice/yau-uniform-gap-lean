module

public import YauGap.Hodge.OneFormEstimate

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- The value of an H¹ jet as an L² tangent field. -/
def oneFormValueL2 (n : ℕ) : OneFormJetL2 n →L[ℝ] Lp (LocalAmbient n) 2 (sphereVolume n) :=
  (WithLp.fstL 2 ℝ (LocalAmbient n) (CovariantTensor n)).compLpL 2 (sphereVolume n)

theorem oneFormValueL2_smooth_ae {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    (oneFormValueL2 n (oneFormJetL2 V hV) : LocalAmbient n → LocalAmbient n)
      =ᵐ[sphereVolume n] radialTangentField V := by
  filter_upwards [(WithLp.fstL 2 ℝ (LocalAmbient n) (CovariantTensor n)).coeFn_compLpL (oneFormJetL2 V hV),
    oneFormJetL2_ae hV] with q hq hVq
  exact hq.trans (congrArg (WithLp.fstL 2 ℝ (LocalAmbient n) (CovariantTensor n)) hVq)

/-- A continuous ambient vector field defines an L² vector field on the sphere. -/
def roundVectorL2 (W : LocalAmbient n → LocalAmbient n) (hW : Continuous W) :
    Lp (LocalAmbient n) 2 (sphereVolume n) :=
  ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mpr
    (integrable_sphereVolume_of_continuous (hW.norm.pow 2))).toLp W

theorem roundVectorL2_ae {W : LocalAmbient n → LocalAmbient n} (hW : Continuous W) :
    (roundVectorL2 W hW : LocalAmbient n → LocalAmbient n) =ᵐ[sphereVolume n] W :=
  MemLp.coeFn_toLp _

/-- The closure of the actual smooth round one-form jets in the ambient L²
value-and-covariant-derivative space. -/
def oneFormH1 (n : ℕ) : Set (OneFormJetL2 n) :=
  closure (range fun f : {V : LocalAmbient n → LocalAmbient n // ContDiff ℝ ∞ V} => oneFormJetL2 f.val f.property)

private theorem roundIntegral_mul_roundDivergenceMap
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V)
    {φ : LocalAmbient n → ℝ} (hφ : Continuous φ) :
    roundIntegral n (roundRestrict φ hφ * roundDivergenceMap V hV) =
      ∫ q in sphere (0 : LocalAmbient n) 1, φ q * sphereDivergence (radialTangentField V) q ∂μHE[n + 1] := by
  let W := radialTangentField V
  let F := fun q => φ q * sphereDivergence W q
  have hμ : (roundVolume n).map Subtype.val =
      (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) :=
    (map_roundVolume n).trans (sphereVolume_eq_hausdorff_restrict n)
  have hC : ContinuousOn F (sphere 0 1) := by
    intro q hq
    have hq1 : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq1
    have hD := continuousAt_sphereDivergence_of_contDiffAt
      ((contDiffAt_radialTangentField hq0 (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).of_le (by simp))
    have hFD : ContinuousAt F q := hφ.continuousAt.mul hD
    exact hFD.continuousWithinAt
  have hm : AEStronglyMeasurable F ((roundVolume n).map Subtype.val) := by
    rw [hμ]
    exact hC.aestronglyMeasurable isClosed_sphere.measurableSet
  change (∫ q : RoundSphere n, F q.val ∂roundVolume n) = _
  rw [← integral_map measurable_subtypeVal.aemeasurable hm, hμ]

/-- The smooth approximations converge strongly in the actual H¹ one-form jet
space to a field orthogonal to every smooth gradient in spherical L². -/
theorem exists_coexact_h1_limit {V : LocalAmbient n → LocalAmbient n}
    (hn : 0 < n) (hV : ContDiff ℝ ∞ V) :
    ∃ A : ℕ → SmoothSphereTests n,
      ∃ hW : ∀ j, ContDiff ℝ ∞ (fun q => V q - gradient (A j).val q),
        ∃ z ∈ oneFormH1 n,
          Tendsto (fun j => oneFormJetL2 (fun q => V q - gradient (A j).val q) (hW j)) atTop (𝓝 z) ∧
          Tendsto (fun j => roundLaplaceLinear n (A j)) atTop (𝓝 (roundDivergenceMap V hV)) ∧
          ‖z‖ ^ 2 ≤ (∫ q, exteriorEnergy V q ∂sphereVolume n) ∧
          ∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
            (∫ q, ⟪roundGradient φ q, oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n) = 0 := by
  obtain ⟨A, hW, hA, hC⟩ := exists_cauchy_coexact_jets hn hV
  let W := fun j q => V q - gradient (A j).val q
  let w := fun j => oneFormJetL2 (W j) (hW j)
  have hCw : CauchySeq w := hC
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCw
  have hzH : z ∈ oneFormH1 n := isClosed_closure.mem_of_tendsto hz
    (Eventually.of_forall fun j => subset_closure ⟨⟨W j, hW j⟩, rfl⟩)
  refine ⟨A, hW, z, hzH, hz, hA, norm_sq_coexactJetLimit_le hn hV hA hz, ?_⟩
  intro φ hφ
  let U := roundGradient φ
  have hU : Continuous U :=
    (contDiff_iff_contDiffAt.mpr fun q =>
      contDiffAt_sphereProjectedGradient_of_contDiffAt (hφ.contDiffAt (x := q))).continuous
  let Z := roundVectorL2 U hU
  let I := (innerSL ℝ Z).comp (oneFormValueL2 n)
  have hI (x : OneFormJetL2 n) :
      I x = ∫ q, ⟪roundGradient φ q, oneFormValueL2 n x q⟫_ℝ ∂sphereVolume n := by
    change ⟪Z, oneFormValueL2 n x⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [roundVectorL2_ae hU] with q hq
    rw [show Z q = U q from hq]
  let Q := (roundIntegral n).comp
    ((ContinuousLinearMap.mul ℝ C(RoundSphere n, ℝ)) (roundRestrict φ hφ.continuous))
  have hDiv :
      Tendsto (fun j => roundDivergenceMap (W j) (hW j)) atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => roundDivergenceMap V hV) atTop
        (𝓝 (roundDivergenceMap V hV)) := tendsto_const_nhds
    have hT := hConst.sub hA
    rw [sub_self] at hT
    refine hT.congr fun j => ?_
    apply ContinuousMap.ext
    intro q
    have hq : ‖q.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using q.property
    change sphereDivergence (radialTangentField V) q.val - roundLaplacian (A j).val q.val =
      sphereDivergence (radialTangentField (W j)) q.val
    exact (divergence_radialTangentField_sub_gradient hV (A j).property hq).symm
  have hEq (j : ℕ) : I (w j) = -Q (roundDivergenceMap (W j) (hW j)) := by
    rw [hI]
    change (∫ q, ⟪roundGradient φ q, oneFormValueL2 n (oneFormJetL2 (W j) (hW j)) q⟫_ℝ ∂sphereVolume n) = _
    have hL : (∫ q, ⟪roundGradient φ q, oneFormValueL2 n (oneFormJetL2 (W j) (hW j)) q⟫_ℝ ∂sphereVolume n) =
      ∫ q, ⟪roundGradient φ q, radialTangentField (W j) q⟫_ℝ ∂sphereVolume n := by
      apply integral_congr_ae
      filter_upwards [oneFormValueL2_smooth_ae (hW j)] with q hq
      rw [hq]
    rw [hL, sphereVolume_eq_hausdorff_restrict]
    rw [integrationByParts_roundField
      (fun q hq => contDiffAt_radialTangentField hq (hW j).contDiffAt)
      (fun q _ => inner_radialTangentField_position (W j) q) hφ]
    congr 1
    exact (roundIntegral_mul_roundDivergenceMap (hW j) hφ.continuous).symm
  have hTD := (((Q.continuous.tendsto 0).comp hDiv).neg).congr (fun j => (hEq j).symm)
  rw [map_zero, neg_zero] at hTD
  rw [← hI]
  exact tendsto_nhds_unique ((I.continuous.tendsto z).comp hz) hTD

end

end YauGap.Hodge
