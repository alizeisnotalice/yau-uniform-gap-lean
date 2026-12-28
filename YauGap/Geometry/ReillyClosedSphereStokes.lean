module

public import YauGap.Geometry.ReillySphereHemisphere
public import YauGap.Geometry.ReillyChartNeighborhood
public import YauGap.Geometry.ReillySphereStokes
public import YauGap.Green.Localization

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

private theorem sphere_eq_unitNormSet : sphere (0 : LocalAmbient n) 1 = {q | ‖q‖ = 1} := by
  ext q
  simp

/-- Every point of the sphere admits a compact regular parameter box whose open
interior contains a relative neighborhood of the point. -/
theorem exists_sphereBox_neighborhood {q : LocalAmbient n} (hq : ‖q‖ = 1)
    {A : Set (LocalAmbient n)} (hA : A ∈ 𝓝 q) :
    ∃ (X : LocalModel (n + 1) → LocalAmbient n) (a b : Fin (n + 1) → ℝ)
      (V : Set (LocalAmbient n)),
      a ≤ b ∧ IsOpen V ∧ q ∈ V ∧ Area.Regular (ball 0 1) X ∧
      WithLp.toLp 2 '' Icc a b ⊆ ball 0 1 ∧
      (∀ z ∈ ball 0 1, ‖X z‖ = 1) ∧
      X '' (WithLp.toLp 2 '' Icc a b) ⊆ A ∧
      sphere 0 1 ∩ V ⊆ X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (a i) (b i))) := by
  obtain ⟨X, Y, hReg, hY, hXq, hYq, _, hImg, hInv⟩ := exists_hemisphereGraph_with_inverse hq
  have hX : ContinuousAt X 0 :=
    (hReg.2.1.contDiffAt (Metric.ball_mem_nhds _ zero_lt_one)).continuousAt
  have hYX : Y (X 0) = 0 := by rwa [hXq]
  have hO : ball (0 : LocalModel (n + 1)) 1 ∩ X ⁻¹' A ∈ 𝓝 0 := by
    have hXA : A ∈ 𝓝 (X 0) := by rwa [hXq]
    exact inter_mem (Metric.ball_mem_nhds _ zero_lt_one) (hX.tendsto hXA)
  have hNear : ∀ᶠ y in 𝓝 q, 0 < ⟪q, y⟫_ℝ := by
    apply (isOpen_lt continuous_const (innerSL ℝ q).continuous).mem_nhds
    change 0 < ⟪q, q⟫_ℝ
    simp [hq]
  have hInvNear : ∀ᶠ y in 𝓝 (X 0), y ∈ sphere 0 1 → X (Y y) = y := by
    rw [hXq]
    exact hNear.mono fun y hy hyS => hInv y (by simpa [mem_sphere, dist_zero_right] using hyS) hy
  obtain ⟨r, hr, V, hV, hqV, hSub, hCover⟩ :=
    exists_coordinateBox_of_local_inverse hO hY.continuous.continuousAt hYX hInvNear
  simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_sub, zero_add] at hSub hCover
  refine ⟨X, fun _ => -r, fun _ => r, V, fun _ => by linarith, hV, hXq ▸ hqV, hReg,
    hSub.trans inter_subset_left, ?_, ?_, hCover⟩
  · intro z hz
    have h : X z ∈ X '' ball (0 : LocalModel (n + 1)) 1 := mem_image_of_mem X hz
    rw [hImg] at h
    exact h.1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hSub hz).2

/-- The unit sphere has finite normalized Hausdorff volume. -/
theorem measure_unitSphere_ne_top :
    (μHE[n + 1] : Measure (LocalAmbient n)) (sphere 0 1) ≠ ⊤ := by
  let S := sphere (0 : LocalAmbient n) 1
  have hC (q : S) : ∃ (V K : Set (LocalAmbient n)), IsOpen V ∧ q.val ∈ V ∧
      S ∩ V ⊆ K ∧ (μHE[n + 1] : Measure (LocalAmbient n)) K ≠ ⊤ := by
    have hq : ‖q.val‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using q.property
    obtain ⟨X, a, b, V, _, hV, hqV, hReg, hSub, _, _, hCover⟩ :=
      exists_sphereBox_neighborhood hq (A := univ) univ_mem
    let K := WithLp.toLp 2 '' Icc a b
    have hK : IsCompact K := isCompact_Icc.image
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous)
    refine ⟨V, X '' K, hV, hqV, hCover.trans (image_mono (image_mono ?_)),
      measure_regular_chart_image_ne_top hReg hK hSub⟩
    intro x hx
    exact ⟨fun i => ((mem_pi.mp hx i (mem_univ _)).1).le,
      fun i => ((mem_pi.mp hx i (mem_univ _)).2).le⟩
  choose V K hV hqV hVK hK using hC
  obtain ⟨I, hI⟩ := (isCompact_sphere (0 : LocalAmbient n) 1).elim_finite_subcover
    V hV (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hqV ⟨q, hq⟩⟩)
  have hSub : S ⊆ ⋃ q ∈ I, K q := by
    intro q hq
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hI hq)
    obtain ⟨hyI, hqy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyI, hVK y ⟨hq, hqy⟩⟩⟩
  apply ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun y _ => hK y))
  exact (measure_mono hSub).trans (measure_biUnion_finset_le I K)

theorem sphereDivergence_eq_zero_of_eventually_zero
    {W : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n}
    (hW : W =ᶠ[𝓝 q] (fun _ => 0)) : sphereDivergence W q = 0 := by
  have hD := (hasFDerivAt_const (𝕜 := ℝ) (0 : LocalAmbient n) q).fderiv
  change fderiv ℝ (fun _ : LocalAmbient n => (0 : LocalAmbient n)) q = 0 at hD
  unfold sphereDivergence
  rw [hW.fderiv_eq (𝕜 := ℝ), hD]
  simp

/-- The integral of the divergence of a smooth tangent vector field on the whole
unit sphere vanishes. The proof uses compactly supported chart tests. -/
theorem integral_sphereDivergence_eq_zero
    {W : LocalAmbient n → LocalAmbient n} (hW : ContDiff ℝ ∞ W)
    (hTan : ∀ q, ‖q‖ = 1 → ⟪q, W q⟫_ℝ = 0) :
    (∫ q in sphere 0 1, sphereDivergence W q ∂μHE[n + 1]) = 0 := by
  let S := sphere (0 : LocalAmbient n) 1
  let P (g : LocalAmbient n → ℝ) :=
    (∫ y in S, sphereDivergence (fun q => g q • W q) y ∂μHE[n + 1]) = 0
  have hS : IsCompact S := isCompact_sphere _ _
  have hμ : (μHE[n + 1] : Measure (LocalAmbient n)) S ≠ ⊤ := measure_unitSphere_ne_top
  suffices P (fun _ => 1) by simpa only [P, one_smul, S] using this
  refine Green.localize_test hS P ?_ ?_ ?_ _ contDiff_const
  · intro g _ hg
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    apply sphereDivergence_eq_zero_of_eventually_zero
    have hy' : y ∉ tsupport g := fun h => Set.disjoint_left.mp hg hy h
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy'] with z hz
    simp [hz]
  · intro g k hg hk hPg hPk
    have hG : ContDiff ℝ ∞ (fun y => g y • W y) := hg.smul hW
    have hK : ContDiff ℝ ∞ (fun y => k y • W y) := hk.smul hW
    have hI (B : LocalAmbient n → LocalAmbient n) (hB : ContDiff ℝ ∞ B) :
        IntegrableOn (sphereDivergence B) S μHE[n + 1] := by
      have hC : ContinuousOn (sphereDivergence B) S := fun y _ =>
        (continuousAt_sphereDivergence_of_contDiffAt (hB.contDiffAt.of_le (by simp))).continuousWithinAt
      exact hC.integrableOn_of_subset_isCompact hS hS.measurableSet Subset.rfl hμ
    have he : (fun q => sphereDivergence (fun y => (g y + k y) • W y) q) =
        fun q => sphereDivergence (fun y => g y • W y) q + sphereDivergence (fun y => k y • W y) q := by
      funext q
      simp only [add_smul]
      exact sphereDivergence_add (hG.differentiable (by simp) q) (hK.differentiable (by simp) q)
    change (∫ q in S, sphereDivergence (fun y => (g y + k y) • W y) q ∂μHE[n + 1]) = 0
    change (∫ q in S, sphereDivergence (fun y => g y • W y) q ∂μHE[n + 1]) = 0 at hPg
    change (∫ q in S, sphereDivergence (fun y => k y • W y) q ∂μHE[n + 1]) = 0 at hPk
    calc
      _ = ∫ q in S, sphereDivergence (fun y => g y • W y) q +
          sphereDivergence (fun y => k y • W y) q ∂μHE[n + 1] :=
        congrArg (fun F : LocalAmbient n → ℝ => ∫ q in S, F q ∂μHE[n + 1]) he
      _ = 0 := by rw [integral_add (hI _ hG) (hI _ hK), hPg, hPk, add_zero]
  · intro q hq
    have hqu : ‖q‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using hq
    obtain ⟨X, a, b, V, hab, hV, hqV, hReg, hSub, hSphere, _, hCover⟩ :=
      exists_sphereBox_neighborhood hqu (A := univ) univ_mem
    refine ⟨V, hV, hqV, ?_⟩
    intro g hg hs
    let Wg (y : LocalAmbient n) := g y • W y
    have hWg : ContDiff ℝ ∞ Wg := hg.smul hW
    have hWgt (y : LocalAmbient n) (hy : ‖y‖ = 1) : ⟪y, Wg y⟫_ℝ = 0 := by
      simp [Wg, real_inner_smul_right, hTan y hy]
    let K := X '' (WithLp.toLp 2 '' Icc a b)
    have hKS : K ⊆ S := by
      rintro y ⟨u, hu, rfl⟩
      change X u ∈ sphere 0 1
      rw [sphere_eq_unitNormSet]
      exact hSphere _ (hSub hu)
    have hOpenK : X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (a i) (b i))) ⊆ K := by
      apply image_mono
      apply image_mono
      intro z hz
      exact ⟨fun i => ((mem_pi.mp hz i (mem_univ _)).1).le,
        fun i => ((mem_pi.mp hz i (mem_univ _)).2).le⟩
    have hOffV (y : LocalAmbient n) (hy : y ∉ V) : sphereDivergence Wg y = 0 := by
      apply sphereDivergence_eq_zero_of_eventually_zero
      have hyg : y ∉ tsupport g := fun h => hy (hs h)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hyg] with z hz
      simp [Wg, hz]
    have hInt := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hKS
      (f := sphereDivergence Wg) (μ := μHE[n + 1])
      (fun y hy => hOffV y (fun hyV => hy.2 (hOpenK (hCover ⟨hy.1, hyV⟩))))
    change (∫ q in S, sphereDivergence Wg q ∂μHE[n + 1]) = 0
    rw [hInt]
    refine integral_sphereDivergence_box_eq_zero_of_zero_faces hab hReg hSub hSphere
      (fun _ _ => hWg.contDiffAt) hWgt ?_
    intro i c hc y hy
    have hci : a i ≤ c ∧ c ≤ b i := by
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, hab i⟩
      · exact ⟨hab i, le_rfl⟩
    have hyS : y ∈ S := hKS (chartCoordinateFace_subset_image_box X hci hy)
    have hyV : y ∉ V := fun h => Set.disjoint_left.mp
      (disjoint_chartCoordinateFace_image_openBox hab hc hReg hSub) hy (hCover ⟨hyS, h⟩)
    have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyV (hs h))
    simp [Wg, hgy]

end

end YauGap.Geometry
