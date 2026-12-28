module

public import YauGap.Geometry.ReillyTwoBoxStokes
public import YauGap.Geometry.ReillySplitChartBox
public import YauGap.Geometry.ReillyClosedSphereStokes

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The divergence integrand for a scalar cutoff on a piecewise smooth sphere field. -/
def sphereDivergenceTest (W : LocalAmbient n → LocalAmbient n) (D g : LocalAmbient n → ℝ)
    (q : LocalAmbient n) : ℝ := g q * D q + fderiv ℝ g q (W q)

theorem sphereDivergenceTest_eq_zero_of_notMem_tsupport
    {W : LocalAmbient n → LocalAmbient n} {D g : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hq : q ∉ tsupport g) : sphereDivergenceTest W D g q = 0 := by
  have hg := notMem_tsupport_iff_eventuallyEq.mp hq
  have hD := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q).fderiv
  change fderiv ℝ (0 : LocalAmbient n → ℝ) q = 0 at hD
  have h0 : g q = 0 := hg.self_of_nhds
  rw [sphereDivergenceTest, h0, hg.fderiv_eq (𝕜 := ℝ), hD]
  simp

theorem integrable_piecewiseSphereTest {M : Set (LocalAmbient n)}
    (hM : MeasurableSet M) (hMS : M ⊆ sphere 0 1)
    {W : LocalAmbient n → LocalAmbient n} {D J g : LocalAmbient n → ℝ}
    (hW : IntegrableOn W (sphere 0 1 \ M) μHE[n + 1])
    (hD : IntegrableOn D (sphere 0 1 \ M) μHE[n + 1]) (hJ : IntegrableOn J M μHE[n])
    (hg : ContDiff ℝ ∞ g) :
    IntegrableOn (sphereDivergenceTest W D g) (sphere 0 1 \ M) μHE[n + 1] ∧
      IntegrableOn (fun y => g y * J y) M μHE[n] := by
  let S := sphere (0 : LocalAmbient n) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hO : MeasurableSet (S \ M) := hS.measurableSet.diff hM
  let μ := (μHE[n + 1] : Measure (LocalAmbient n)).restrict (S \ M)
  let η := (μHE[n] : Measure (LocalAmbient n)).restrict M
  obtain ⟨C, hC⟩ := (hS.image hg.continuous).isBounded.exists_norm_le
  have hgμ : ∀ᵐ y ∂μ, ‖g y‖ ≤ C :=
    (ae_restrict_mem hO).mono fun y hy => hC _ (mem_image_of_mem _ hy.1)
  have hgη : ∀ᵐ y ∂η, ‖g y‖ ≤ C :=
    (ae_restrict_mem hM).mono fun y hy => hC _ (mem_image_of_mem _ (hMS hy))
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨C', hC'⟩ := (hS.image hdg).isBounded.exists_norm_le
  have hE : Continuous (fun z : ((LocalAmbient n) →L[ℝ] ℝ) × LocalAmbient n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  letI : MeasurableSpace (LocalAmbient n →L[ℝ] ℝ) := borel _
  letI : BorelSpace (LocalAmbient n →L[ℝ] ℝ) := ⟨rfl⟩
  have hFA : AEStronglyMeasurable (fderiv ℝ g) μ := hdg.measurable.aestronglyMeasurable
  have hWB : AEStronglyMeasurable W μ := hW.aestronglyMeasurable
  have hEval : AEStronglyMeasurable (fun y => fderiv ℝ g y (W y)) μ :=
    hE.comp_aestronglyMeasurable (hFA.prodMk hWB)
  have hPair : Integrable (fun y => fderiv ℝ g y (W y)) μ := by
    refine Integrable.mono' (g := fun y => C' * ‖W y‖) (hW.norm.const_mul _) hEval ?_
    filter_upwards [ae_restrict_mem hO] with y hy
    exact ((fderiv ℝ g y).le_opNorm (W y)).trans
      (mul_le_mul_of_nonneg_right (hC' _ (mem_image_of_mem _ hy.1)) (norm_nonneg _))
  exact ⟨(hD.bdd_mul hg.continuous.measurable.aestronglyMeasurable hgμ).add hPair,
    hJ.bdd_mul hg.continuous.measurable.aestronglyMeasurable hgη⟩

/-- Scalar cutoffs localize the divergence identity. Compactness of the sphere
and integrability suffice to patch the individual chart identities. -/
theorem integral_piecewiseSphere_of_local
    {M : Set (LocalAmbient n)} (hM : M ⊆ sphere 0 1)
    {W : LocalAmbient n → LocalAmbient n} {D J : LocalAmbient n → ℝ}
    (hIntegrable : ∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g →
      IntegrableOn (sphereDivergenceTest W D g) (sphere 0 1 \ M) μHE[n + 1] ∧
      IntegrableOn (fun q => g q * J q) M μHE[n])
    (hLocal : ∀ q ∈ sphere (0 : LocalAmbient n) 1, ∃ V, IsOpen V ∧ q ∈ V ∧
      ∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ V →
        (∫ y in sphere 0 1 \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) =
          ∫ y in M, g y * J y ∂μHE[n])
    {g : LocalAmbient n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ y in sphere 0 1 \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) =
      ∫ y in M, g y * J y ∂μHE[n] := by
  let S := sphere (0 : LocalAmbient n) 1
  let P (g : LocalAmbient n → ℝ) :=
    (∫ y in S \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) = ∫ y in M, g y * J y ∂μHE[n]
  exact Green.localize_test (isCompact_sphere _ _) P (by
      intro g _ hDisj
      have hz (y : LocalAmbient n) (hy : y ∈ S) : y ∉ tsupport g := fun h => Set.disjoint_left.mp hDisj hy h
      change (∫ y in S \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) = ∫ y in M, g y * J y ∂μHE[n]
      have h₁ := setIntegral_eq_zero_of_forall_eq_zero (μ := μHE[n + 1])
        (fun (y : LocalAmbient n) (hy : y ∈ S \ M) => sphereDivergenceTest_eq_zero_of_notMem_tsupport
          (W := W) (D := D) (hz y hy.1))
      have h₂ := setIntegral_eq_zero_of_forall_eq_zero (μ := μHE[n])
        (fun (y : LocalAmbient n) (hy : y ∈ M) => show g y * J y = 0 by
          rw [image_eq_zero_of_notMem_tsupport (hz y (hM hy)), zero_mul])
      rw [h₁, h₂]) (by
      intro g k hg hk hPg hPk
      change (∫ y in S \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) = ∫ y in M, g y * J y ∂μHE[n] at hPg
      change (∫ y in S \ M, sphereDivergenceTest W D k y ∂μHE[n + 1]) = ∫ y in M, k y * J y ∂μHE[n] at hPk
      have hTest : sphereDivergenceTest W D (fun q => g q + k q) =
          fun q => sphereDivergenceTest W D g q + sphereDivergenceTest W D k q := by
        funext q
        have hD := (hg.differentiable (by simp) q).hasFDerivAt.add
          (hk.differentiable (by simp) q).hasFDerivAt
        change HasFDerivAt (fun y => g y + k y) _ q at hD
        simp only [sphereDivergenceTest, hD.fderiv, add_mul]
        change (g q * D q + k q * D q) + (fderiv ℝ g q (W q) + fderiv ℝ k q (W q)) = _
        ring
      change (∫ y in S \ M, sphereDivergenceTest W D (fun q => g q + k q) y ∂μHE[n + 1]) =
        ∫ y in M, (g y + k y) * J y ∂μHE[n]
      rw [hTest, integral_add (hIntegrable g hg).1 (hIntegrable k hk).1,
        hPg, hPk]
      simp only [add_mul]
      exact (integral_add (hIntegrable g hg).2 (hIntegrable k hk).2).symm) hLocal g hg

/-- Local Stokes for a cutoff in a sphere chart whose closed box misses the hypersurface. -/
theorem integral_piecewiseSphere_interior_box
    {M V : Set (LocalAmbient n)} (hM : MeasurableSet M) (hMV : Disjoint M V)
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (hReg : Area.Regular O X)
    (hSub : closedCoordinateBox a b ⊆ O)
    (hSphere : ∀ p ∈ O, ‖X p‖ = 1)
    (hInside : X '' closedCoordinateBox a b ⊆ sphere 0 1 \ M)
    (hCover : (sphere 0 1 \ M) ∩ V ⊆ X '' openCoordinateBox a b)
    {W B : LocalAmbient n → LocalAmbient n} {D J g : LocalAmbient n → ℝ}
    (hB : ∀ q ∈ X '' closedCoordinateBox a b, ContDiffAt ℝ ∞ B q)
    (hTan : ∀ q, ‖q‖ = 1 → ⟪q, B q⟫_ℝ = 0)
    (hEqW : EqOn W B (X '' closedCoordinateBox a b))
    (hEqD : EqOn D (sphereDivergence B) (X '' closedCoordinateBox a b))
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ V) :
    (∫ y in sphere 0 1 \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) =
      ∫ y in M, g y * J y ∂μHE[n] := by
  let K := X '' closedCoordinateBox a b
  let Bg := fun q => g q • B q
  have hBgs (q : LocalAmbient n) (hq : q ∈ K) : ContDiffAt ℝ ∞ Bg q := hg.contDiffAt.smul (hB q hq)
  have hBgt (q : LocalAmbient n) (hq : ‖q‖ = 1) : ⟪q, Bg q⟫_ℝ = 0 := by
    simp [Bg, real_inner_smul_right, hTan q hq]
  have hCompact : IsCompact K :=
    (isCompact_Icc.image (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous).image_of_continuousOn
      (hReg.2.1.continuousOn.mono hSub)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isClosed_sphere.measurableSet.diff hM) hInside
    (fun y hy => sphereDivergenceTest_eq_zero_of_notMem_tsupport (fun h =>
      hy.2 (image_mono (openCoordinateBox_subset_closed a b) (hCover ⟨hy.1, hs h⟩))))]
  have hEq : EqOn (sphereDivergenceTest W D g) (sphereDivergence Bg) K := by
    intro y hy
    have hyS : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using (hInside hy).1
    rw [sphereDivergence_smul ((hB y hy).differentiableAt (by simp))
      (hg.differentiable (by simp) y) ((real_inner_comm _ _).trans (hTan y hyS)), sphereDivergenceTest]
    rw [hEqW hy, hEqD hy]
  rw [setIntegral_congr_fun hCompact.measurableSet hEq]
  have hz : (∫ y in M, g y * J y ∂μHE[n]) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.mp hMV hy (hs h)), zero_mul]
  rw [hz]
  refine integral_sphereDivergence_box_eq_zero_of_zero_faces hab hReg hSub hSphere hBgs hBgt ?_
  intro i c hc y hy
  have hci : a i ≤ c ∧ c ≤ b i := by
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, hab i⟩
    · exact ⟨hab i, le_rfl⟩
  have hyS := hInside (chartCoordinateFace_subset_image_box X hci hy)
  have hyV : y ∉ V := fun h => Set.disjoint_left.mp
    (disjoint_chartCoordinateFace_image_openBox hab hc hReg hSub) hy (hCover ⟨hyS, h⟩)
  have hg0 : g y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyV (hs h))
  simp [Bg, hg0]

/-- Stokes for a cutoff supported in one boundary chart, with the genuine outward
flux on the zero face. Each smooth representative is used on its own open half-box. -/
theorem integral_piecewiseSphere_boundary_box
    {M V : Set (LocalAmbient n)} (hM : MeasurableSet M) (hMS : M ⊆ sphere 0 1)
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1)) (hab : a ≤ b) (hai : a i < 0) (hbi : 0 < b i)
    (hReg : Area.Regular O X) (hSub : closedCoordinateBox a b ⊆ O)
    (hX : ∀ p ∈ O, ‖X p‖ = 1 ∧ (X p ∈ M ↔ p i = 0))
    (hCover : sphere 0 1 ∩ V ⊆ X '' openCoordinateBox a b)
    {W WL WR : LocalAmbient n → LocalAmbient n} {D J g : LocalAmbient n → ℝ}
    (hWL : ∀ y ∈ X '' closedCoordinateBox a (update b i 0), ContDiffAt ℝ ∞ WL y)
    (hWR : ∀ y ∈ X '' closedCoordinateBox (update a i 0) b, ContDiffAt ℝ ∞ WR y)
    (hTanL : ∀ q, ‖q‖ = 1 → ⟪q, WL q⟫_ℝ = 0)
    (hTanR : ∀ q, ‖q‖ = 1 → ⟪q, WR q⟫_ℝ = 0)
    (hEqWL : EqOn W WL (X '' openCoordinateBox a (update b i 0)))
    (hEqWR : EqOn W WR (X '' openCoordinateBox (update a i 0) b))
    (hEqDL : EqOn D (sphereDivergence WL) (X '' openCoordinateBox a (update b i 0)))
    (hEqDR : EqOn D (sphereDivergence WR) (X '' openCoordinateBox (update a i 0) b))
    (hJ : EqOn J (fun q => chartBoxCoordinateFlux X WL a (update b i 0) i q -
      chartBoxCoordinateFlux X WR (update a i 0) b i q) (chartCoordinateFace X a b i 0))
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ V)
    (hInt : IntegrableOn (sphereDivergenceTest W D g) (sphere 0 1 \ M) μHE[n + 1]) :
    (∫ y in sphere 0 1 \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) =
      ∫ y in M, g y * J y ∂μHE[n] := by
  let S := sphere (0 : LocalAmbient n) 1
  let Dg := sphereDivergenceTest W D g
  let bl := update b i (0 : ℝ)
  let ar := update a i (0 : ℝ)
  let L := X '' openCoordinateBox a bl
  let R := X '' openCoordinateBox ar b
  let I := chartCoordinateFace X a b i 0
  have hbl : bl ≤ b := update_upper_le_self hbi.le
  have har : a ≤ ar := self_le_update_lower hai.le
  have habL : a ≤ bl := fun j => by
    by_cases hj : j = i
    · subst j; simpa [bl] using hai.le
    · simpa [bl, update_of_ne hj] using hab j
  have habR : ar ≤ b := fun j => by
    by_cases hj : j = i
    · subst j; simpa [ar] using hbi.le
    · simpa [ar, update_of_ne hj] using hab j
  have hSubL := (closedCoordinateBox_mono le_rfl hbl).trans hSub
  have hSubR := (closedCoordinateBox_mono har le_rfl).trans hSub
  have hCutL : openCoordinateBox a bl = openCoordinateBox a b ∩ {p | p i < 0} :=
    openCoordinateBox_lower_split hbi.le
  have hCutR : openCoordinateBox ar b = openCoordinateBox a b ∩ {p | 0 < p i} :=
    openCoordinateBox_upper_split hai.le
  have hOn (p : LocalModel (n + 1)) (hp : p ∈ openCoordinateBox a b) :
      X p ∈ S ∧ (X p ∈ M ↔ p i = 0) := by
    have h := hX p (hSub (openCoordinateBox_subset_closed a b hp))
    exact ⟨by simpa only [S, mem_sphere, dist_zero_right] using h.1, h.2⟩
  have hSL : L ⊆ S \ M := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hCutL] at hp
    exact ⟨(hOn p hp.1).1, fun hy => (ne_of_lt hp.2) ((hOn p hp.1).2.mp hy)⟩
  have hSR : R ⊆ S \ M := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hCutR] at hp
    exact ⟨(hOn p hp.1).1, fun hy => (ne_of_gt hp.2) ((hOn p hp.1).2.mp hy)⟩
  have hCovers : (S \ M) ∩ V ⊆ L ∪ R := by
    rintro y ⟨⟨hyS, hyM⟩, hyV⟩
    obtain ⟨p, hp, rfl⟩ := hCover ⟨hyS, hyV⟩
    rcases lt_or_gt_of_ne (fun hp' => hyM ((hOn p hp).2.mpr hp')) with hp' | hp'
    · exact Or.inl ⟨p, hCutL.symm ▸ ⟨hp, hp'⟩, rfl⟩
    · exact Or.inr ⟨p, hCutR.symm ▸ ⟨hp, hp'⟩, rfl⟩
  have hDisj : Disjoint L R := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨u, hu, he⟩
    rw [hCutL] at hp
    rw [hCutR] at hu
    have hEq := hReg.2.2.2 (hSub (openCoordinateBox_subset_closed a b hu.1))
      (hSub (openCoordinateBox_subset_closed a b hp.1)) he
    have hu' : 0 < u i := hu.2
    rw [hEq] at hu'
    exact lt_asymm hp.2 hu'
  have hMeasBox (a' b' : Fin (n + 1) → ℝ) (hO : closedCoordinateBox a' b' ⊆ O) :
      MeasurableSet (X '' openCoordinateBox a' b') := by
    have hP : openCoordinateBox a' b' ⊆ O := (openCoordinateBox_subset_closed a' b').trans hO
    have hM' : MeasurableSet (openCoordinateBox a' b') :=
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toHomeomorph.measurableEmbedding.measurableSet_image).mpr
        (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo))
    exact hM'.image_of_continuousOn_injOn (hReg.2.1.continuousOn.mono hP) (hReg.2.2.2.mono hP)
  have hUnion : (∫ y in S \ M, Dg y ∂μHE[n + 1]) =
      (∫ y in L, Dg y ∂μHE[n + 1]) + ∫ y in R, Dg y ∂μHE[n + 1] := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ((isClosed_sphere).measurableSet.diff hM)
      (union_subset hSL hSR) (fun y hy => sphereDivergenceTest_eq_zero_of_notMem_tsupport
        (fun hyT => hy.2 (hCovers ⟨hy.1, hs hyT⟩)))]
    exact setIntegral_union hDisj (hMeasBox _ _ hSubR) (hInt.mono_set hSL) (hInt.mono_set hSR)
  have hFace (j : Fin (n + 1)) (c : ℝ) (hc : c = a j ∨ c = b j) :
      Disjoint (chartCoordinateFace X a b j c) V := by
    have hc' : a j ≤ c ∧ c ≤ b j := hc.elim (fun h => h.symm ▸ ⟨le_rfl, hab j⟩)
      (fun h => h.symm ▸ ⟨hab j, le_rfl⟩)
    rw [Set.disjoint_left]
    intro y hy hyV
    have hyS : y ∈ S := by
      obtain ⟨p, hp, rfl⟩ := chartCoordinateFace_subset_image_box X hc' hy
      simpa only [S, mem_sphere, dist_zero_right] using (hX p (hSub hp)).1
    exact Set.disjoint_left.mp (disjoint_chartCoordinateFace_image_openBox hab hc hReg hSub) hy
      (hCover ⟨hyS, hyV⟩)
  have hStop (B : LocalAmbient n → LocalAmbient n) {j : Fin (n + 1)} {c : ℝ}
      (hc : c = a j ∨ c = b j) : EqOn (fun y => g y • B y) 0 (chartCoordinateFace X a b j c) := by
    intro y hy
    have hg0 := image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.mp (hFace j c hc) hy (hs h))
    change g y • B y = 0
    rw [hg0, zero_smul]
  let cutLeft := fun y => g y • WL y
  let cutRight := fun y => g y • WR y
  have hWallL (j : Fin (n + 1)) : EqOn cutLeft 0 (chartCoordinateFace X a bl j (a j)) ∧
      (j ≠ i → EqOn cutLeft 0 (chartCoordinateFace X a bl j (bl j))) := by
    refine ⟨(hStop WL (Or.inl rfl)).mono (chartCoordinateFace_mono X le_rfl hbl j _), ?_⟩
    intro hj
    have hj' : bl j = b j := update_of_ne hj _ _
    exact (hStop WL (Or.inr hj')).mono (chartCoordinateFace_mono X le_rfl hbl j _)
  have hWallR (j : Fin (n + 1)) : (j ≠ i → EqOn cutRight 0 (chartCoordinateFace X ar b j (ar j))) ∧
      EqOn cutRight 0 (chartCoordinateFace X ar b j (b j)) := by
    refine ⟨?_, (hStop WR (Or.inr rfl)).mono (chartCoordinateFace_mono X har le_rfl j _)⟩
    intro hj
    have hj' : ar j = a j := update_of_ne hj _ _
    exact (hStop WR (Or.inl hj')).mono (chartCoordinateFace_mono X har le_rfl j _)
  have hGL (y : LocalAmbient n) (hy : y ∈ X '' closedCoordinateBox a bl) : ContDiffAt ℝ ∞ cutLeft y :=
    hg.contDiffAt.smul (hWL y hy)
  have hGR (y : LocalAmbient n) (hy : y ∈ X '' closedCoordinateBox ar b) : ContDiffAt ℝ ∞ cutRight y :=
    hg.contDiffAt.smul (hWR y hy)
  have hTestL : EqOn Dg (sphereDivergence cutLeft) L := by
    intro y hy
    have hyS : ‖y‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using (hSL hy).1
    have hWLd := (hWL y (image_mono (openCoordinateBox_subset_closed a bl) hy)).differentiableAt (by simp)
    rw [sphereDivergence_smul hWLd (hg.differentiable (by simp) y) ((real_inner_comm _ _).trans (hTanL y hyS))]
    change g y * D y + fderiv ℝ g y (W y) = _
    rw [hEqDL hy, hEqWL hy]
  have hTestR : EqOn Dg (sphereDivergence cutRight) R := by
    intro y hy
    have hyS : ‖y‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using (hSR hy).1
    have hWRd := (hWR y (image_mono (openCoordinateBox_subset_closed ar b) hy)).differentiableAt (by simp)
    rw [sphereDivergence_smul hWRd (hg.differentiable (by simp) y) ((real_inner_comm _ _).trans (hTanR y hyS))]
    change g y * D y + fderiv ℝ g y (W y) = _
    rw [hEqDR hy, hEqWR hy]
  have hSphere (p : LocalModel (n + 1)) (hp : p ∈ O) : ‖X p‖ = 1 := (hX p hp).1
  have hTwo := integral_sphereDivergence_adjacent_boxes_eq_interface i habL habR
    (by simp [bl, ar]) (fun j hj => by simp [bl, ar, update_of_ne hj])
    hReg hSubL hSubR hSphere hGL hGR
    (fun q hq => by simp [cutLeft, real_inner_smul_right, hTanL q hq])
    (fun q hq => by simp [cutRight, real_inner_smul_right, hTanR q hq]) hWallL hWallR
  have hI : I ⊆ M := by
    rintro _ ⟨p, hp, rfl⟩
    have h0 : coordinateFaceLift i 0 p i = 0 := by
      rw [coordinateFaceLift_eq_insertNth]
      simp
    exact (hX _ (hSub (mapsTo_coordinateFaceLift_box ⟨hai.le, hbi.le⟩ hp))).2.mpr h0
  have hCoverM : M ∩ V ⊆ I := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := hCover ⟨hMS hy.1, hy.2⟩
    exact mem_chartCoordinateFace_of_coord_eq (openCoordinateBox_subset_closed a b hp)
      ((hOn p hp).2.mp hy.1)
  have hMid : (∫ y in M, g y * J y ∂μHE[n]) = ∫ y in I, g y * J y ∂μHE[n] :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hM hI (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hCoverM ⟨hy.1, hs h⟩)), zero_mul])
  change (∫ y in S \ M, Dg y ∂μHE[n + 1]) = _
  rw [hUnion, setIntegral_congr_fun (hMeasBox _ _ hSubL) hTestL,
    setIntegral_congr_fun (hMeasBox _ _ hSubR) hTestR]
  change (∫ y in X '' openCoordinateBox a bl, sphereDivergence cutLeft y ∂μHE[n + 1]) +
    (∫ y in X '' openCoordinateBox ar b, sphereDivergence cutRight y ∂μHE[n + 1]) = _
  rw [restrict_image_open_box_eq_closed_box hReg hSubL, restrict_image_open_box_eq_closed_box hReg hSubR,
    hTwo, show bl i = 0 by simp [bl], chartCoordinateFace_lower_split_at_cut, hMid]
  apply setIntegral_congr_fun (isCompact_chartCoordinateFace ⟨hai.le, hbi.le⟩
    (hReg.2.1.continuousOn.mono hSub)).measurableSet
  intro y hy
  change chartBoxCoordinateFlux X cutLeft a bl i y - chartBoxCoordinateFlux X cutRight ar b i y = g y * J y
  rw [hJ hy, chartBoxCoordinateFlux, chartBoxCoordinateFlux]
  simp only [cutLeft, cutRight, real_inner_smul_left, mul_sub]
  rfl

/-- Regular chart data of a two-sided sphere field at a point of its interface.
The jump is required to agree with the difference of the actual unit conormal fluxes. -/
structure SphereInterfaceFieldChart (M : Set (LocalAmbient n))
    (W : LocalAmbient n → LocalAmbient n) (D J : LocalAmbient n → ℝ) (q : LocalAmbient n) where
  X : LocalModel (n + 1) → LocalAmbient n
  O : Set (LocalModel (n + 1))
  a : Fin (n + 1) → ℝ
  b : Fin (n + 1) → ℝ
  i : Fin (n + 1)
  V : Set (LocalAmbient n)
  leftField : LocalAmbient n → LocalAmbient n
  rightField : LocalAmbient n → LocalAmbient n
  ordered : a ≤ b
  lower : a i < 0
  upper : 0 < b i
  openV : IsOpen V
  memV : q ∈ V
  regular : Area.Regular O X
  box_subset : closedCoordinateBox a b ⊆ O
  interface : ∀ p ∈ O, ‖X p‖ = 1 ∧ (X p ∈ M ↔ p i = 0)
  covers : sphere 0 1 ∩ V ⊆ X '' openCoordinateBox a b
  smooth_left : ∀ y ∈ X '' closedCoordinateBox a (update b i 0), ContDiffAt ℝ ∞ leftField y
  smooth_right : ∀ y ∈ X '' closedCoordinateBox (update a i 0) b, ContDiffAt ℝ ∞ rightField y
  tangent_left : ∀ y, ‖y‖ = 1 → ⟪y, leftField y⟫_ℝ = 0
  tangent_right : ∀ y, ‖y‖ = 1 → ⟪y, rightField y⟫_ℝ = 0
  field_left : EqOn W leftField (X '' openCoordinateBox a (update b i 0))
  field_right : EqOn W rightField (X '' openCoordinateBox (update a i 0) b)
  divergence_left : EqOn D (sphereDivergence leftField) (X '' openCoordinateBox a (update b i 0))
  divergence_right : EqOn D (sphereDivergence rightField) (X '' openCoordinateBox (update a i 0) b)
  jump : EqOn J (fun y => chartBoxCoordinateFlux X leftField a (update b i 0) i y -
    chartBoxCoordinateFlux X rightField (update a i 0) b i y) (chartCoordinateFace X a b i 0)

/-- Global weak Stokes on the sphere for a piecewise smooth tangent field. Interior
germs describe the field and divergence away from the interface. On the interface,
the chart data describe the two smooth fields and their conormal jump. -/
theorem integral_piecewiseSphere_stokes
    {M : Set (LocalAmbient n)} (hM : IsClosed M) (hMS : M ⊆ sphere 0 1)
    {W : LocalAmbient n → LocalAmbient n} {D J : LocalAmbient n → ℝ}
    (hW : IntegrableOn W (sphere 0 1 \ M) μHE[n + 1])
    (hD : IntegrableOn D (sphere 0 1 \ M) μHE[n + 1]) (hJ : IntegrableOn J M μHE[n])
    (hInterior : ∀ q ∈ sphere (0 : LocalAmbient n) 1 \ M,
      ∃ (A : Set (LocalAmbient n)) (B : LocalAmbient n → LocalAmbient n), IsOpen A ∧ q ∈ A ∧
        (∀ y ∈ (sphere 0 1 \ M) ∩ A, ContDiffAt ℝ ∞ B y) ∧
        (∀ y, ‖y‖ = 1 → ⟪y, B y⟫_ℝ = 0) ∧
        EqOn W B ((sphere 0 1 \ M) ∩ A) ∧ EqOn D (sphereDivergence B) ((sphere 0 1 \ M) ∩ A))
    (hBoundary : ∀ q ∈ M, Nonempty (SphereInterfaceFieldChart M W D J q))
    {g : LocalAmbient n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ y in sphere 0 1 \ M, sphereDivergenceTest W D g y ∂μHE[n + 1]) =
      ∫ y in M, g y * J y ∂μHE[n] := by
  have hI (g : LocalAmbient n → ℝ) (hg : ContDiff ℝ ∞ g) :=
    integrable_piecewiseSphereTest hM.measurableSet hMS hW hD hJ hg
  refine integral_piecewiseSphere_of_local hMS hI ?_ hg
  intro q hq
  by_cases hqM : q ∈ M
  · obtain ⟨C⟩ := hBoundary q hqM
    refine ⟨C.V, C.openV, C.memV, fun g hg hs => ?_⟩
    exact integral_piecewiseSphere_boundary_box hM.measurableSet hMS C.i C.ordered C.lower C.upper
      C.regular C.box_subset C.interface C.covers C.smooth_left C.smooth_right
      C.tangent_left C.tangent_right C.field_left C.field_right C.divergence_left C.divergence_right
      C.jump hg hs (hI g hg).1
  · obtain ⟨A, B, hA, hqA, hB, hTan, hEqW, hEqD⟩ := hInterior q ⟨hq, hqM⟩
    have hqu : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq
    have hN : A ∩ Mᶜ ∈ 𝓝 q := inter_mem (hA.mem_nhds hqA) (hM.isOpen_compl.mem_nhds hqM)
    obtain ⟨X, a, b, V, hab, hV, hqV, hReg, hSub, hSphere, hBox, hCover⟩ :=
      exists_sphereBox_neighborhood hqu hN
    refine ⟨V ∩ Mᶜ, hV.inter hM.isOpen_compl, ⟨hqV, hqM⟩, fun g hg hs => ?_⟩
    have hIn : X '' closedCoordinateBox a b ⊆ (sphere 0 1 \ M) ∩ A := by
      rintro _ ⟨p, hp, rfl⟩
      have hu := hBox ⟨p, hp, rfl⟩
      exact ⟨⟨by simpa only [mem_sphere, dist_zero_right] using hSphere p (hSub hp), hu.2⟩, hu.1⟩
    exact integral_piecewiseSphere_interior_box hM.measurableSet (disjoint_compl_right.mono_right inter_subset_right)
      hab hReg hSub hSphere (hIn.trans inter_subset_left) (fun y hy => hCover ⟨hy.1.1, hy.2.1⟩)
      (fun y hy => hB y (hIn hy)) hTan (hEqW.mono hIn) (hEqD.mono hIn) hg hs

end

end YauGap.Geometry
