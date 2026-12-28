module

public import YauGap.Geometry.ReillyChartStokes
public import YauGap.Geometry.ReillySphereField

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

/-- A compact part of a regular chart has finite induced Hausdorff volume. -/
theorem measure_regular_chart_image_ne_top
    {X : LocalModel n → LocalModel m} {O K : Set (LocalModel n)}
    (hReg : Area.Regular O X) (hK : IsCompact K) (hKO : K ⊆ O) :
    (μHE[n] : Measure (LocalModel m)) (X '' K) ≠ ⊤ := by
  rw [Area.image_area hReg hK.measurableSet hKO]
  have hJ := ((Area.continuousOn_jacobian hReg).mono hKO).integrableOn_compact (μ := volume) hK
  have hJ0 : 0 ≤ᵐ[volume.restrict K] Area.jacobian X :=
    Eventually.of_forall fun _ => Real.sqrt_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hJ hJ0]
  exact ENNReal.ofReal_ne_top

private theorem continuousOn_invFunOn_of_isCompact
    {X : LocalModel n → LocalModel m} {K : Set (LocalModel n)}
    (hK : IsCompact K) (hX : ContinuousOn X K) (hi : InjOn X K) :
    ContinuousOn (invFunOn X K) (X '' K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f := K.domRestrict X
  have he : Topology.IsClosedEmbedding f :=
    (continuousOn_iff_continuous_domRestrict.mp hX).isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h))
  have hpre (q : X '' K) : ∃ x ∈ K, X x = q.val := q.property
  let g (q : X '' K) : K := ⟨invFunOn X K q, invFunOn_mem (hpre q)⟩
  have hg : f ∘ g = (Subtype.val : X '' K → LocalModel m) := by
    funext q
    exact invFunOn_eq (hpre q)
  have hgc : Continuous g := he.isEmbedding.isInducing.continuous_iff.mpr (by
    rw [hg]
    exact continuous_subtypeVal)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hgc)

/-- The flux of an ambient field along an embedded box, oriented toward increasing
coordinate `i` and evaluated using the inverse of the restricted chart. -/
def chartBoxCoordinateFlux (X : LocalModel (n + 1) → LocalModel m) (W : LocalModel m → LocalModel m)
    (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (q : LocalModel m) : ℝ :=
  ⟪W q, chartUpperFaceNormal X (invFunOn X (WithLp.toLp 2 '' Icc a b) q) i⟫_ℝ

theorem chartBoxCoordinateFlux_comp_chart {X : LocalModel (n + 1) → LocalModel m}
    {O : Set (LocalModel (n + 1))} {W : LocalModel m → LocalModel m}
    {a b : Fin (n + 1) → ℝ} {z : LocalModel (n + 1)}
    (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hz : z ∈ WithLp.toLp 2 '' Icc a b) (i : Fin (n + 1)) :
    chartBoxCoordinateFlux X W a b i (X z) = ⟪W (X z), chartUpperFaceNormal X z i⟫_ℝ := by
  unfold chartBoxCoordinateFlux
  rw [(hReg.2.2.2.mono hSub).leftInvOn_invFunOn hz]

theorem continuousOn_chartBoxCoordinateFlux {X : LocalModel (n + 1) → LocalModel m}
    {O : Set (LocalModel (n + 1))} {W : LocalModel m → LocalModel m}
    {a b : Fin (n + 1) → ℝ} (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hW : ContinuousOn W (X '' (WithLp.toLp 2 '' Icc a b))) (i : Fin (n + 1)) :
    ContinuousOn (chartBoxCoordinateFlux X W a b i) (X '' (WithLp.toLp 2 '' Icc a b)) := by
  let K : Set (LocalModel (n + 1)) := WithLp.toLp 2 '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image
    ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous)
  have hInv := continuousOn_invFunOn_of_isCompact hK (hReg.2.1.continuousOn.mono hSub)
    (hReg.2.2.2.mono hSub)
  have hN : ContinuousOn (fun z => chartUpperFaceNormal X z i) K := by
    intro z hz
    have hMed := hReg.2.1.contDiffAt (hReg.1.mem_nhds (hSub hz))
    exact (contDiffAt_chartUpperFaceNormal hMed (hReg.2.2.1 _ (hSub hz)) i).continuousAt.continuousWithinAt
  exact hW.inner (hN.comp hInv (fun _ hq => invFunOn_mem hq))

theorem integrableOn_chartCoordinateFace_flux {X : LocalModel (n + 1) → LocalModel m}
    {O : Set (LocalModel (n + 1))} {W : LocalModel m → LocalModel m}
    {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ} (hc : a i ≤ c ∧ c ≤ b i)
    (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hW : ContinuousOn W (X '' (WithLp.toLp 2 '' Icc a b))) :
    IntegrableOn (chartBoxCoordinateFlux X W a b i) (chartCoordinateFace X a b i c)
      (μHE[n] : Measure (LocalModel m)) := by
  have hC := isCompact_chartCoordinateFace hc (hReg.2.1.continuousOn.mono hSub)
  have hF := (continuousOn_chartBoxCoordinateFlux hReg hSub hW i).mono
    (chartCoordinateFace_subset_image_box X hc)
  apply hF.integrableOn_of_subset_isCompact hC hC.measurableSet Subset.rfl
  have hR := regular_comp_coordinateFaceLift hReg i c
  have hLin : IsCompact (WithLp.toLp 2 '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :
      Set (LocalModel n)) := isCompact_Icc.image ((EuclideanSpace.equiv (Fin n) ℝ).symm).continuous
  exact measure_regular_chart_image_ne_top hR hLin
    (fun _ hy => hSub (mapsTo_coordinateFaceLift_box hc hy))

/-- A smooth tangent sphere field satisfies Stokes on a regular chart box.
The flux integrands and their measurability are supplied by the chart and field. -/
theorem integral_sphereDivergence_box_eq_flux
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {W : LocalAmbient n → LocalAmbient n} {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hSphere : ∀ z ∈ O, ‖X z‖ = 1)
    (hW : ∀ q ∈ X '' (WithLp.toLp 2 '' Icc a b), ContDiffAt ℝ ∞ W q)
    (hWtan : ∀ q, ‖q‖ = 1 → ⟪q, W q⟫_ℝ = 0) :
    (∫ q in X '' (WithLp.toLp 2 '' Icc a b), sphereDivergence W q ∂μHE[n + 1]) =
      ∑ i : Fin (n + 1),
        ((∫ q in chartCoordinateFace X a b i (b i), chartBoxCoordinateFlux X W a b i q ∂μHE[n]) -
          ∫ q in chartCoordinateFace X a b i (a i), chartBoxCoordinateFlux X W a b i q ∂μHE[n]) := by
  let K : Set (LocalModel (n + 1)) := WithLp.toLp 2 '' Icc a b
  let P := chartPullbackVector X W
  have hK : IsCompact K := isCompact_Icc.image
    ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous)
  have hKimg : IsCompact (X '' K) := hK.image_of_continuousOn (hReg.2.1.continuousOn.mono hSub)
  have hψ (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : WithLp.toLp 2 z ∈ K := ⟨z, hz, rfl⟩
  have hMed (z : LocalModel (n + 1)) (hz : z ∈ O) : ContDiffAt ℝ ∞ X z :=
    hReg.2.1.contDiffAt (hReg.1.mem_nhds hz)
  have hSmooth (z : LocalModel (n + 1)) (hz : z ∈ K) : ContDiffAt ℝ ∞ W (X z) :=
    hW (X z) (mem_image_of_mem _ hz)
  have hP (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : ContDiffAt ℝ 1 P (WithLp.toLp 2 z) :=
    (contDiffAt_chartPullbackVector (hMed _ (hSub (hψ z hz))) (hSmooth _ (hψ z hz))
      (hReg.2.2.1 _ (hSub (hψ z hz)))).of_le (by simp)
  have hDiv (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) :
      sphereDivergence W (X (WithLp.toLp 2 z)) =
        chartDivergence X (fun x => fderiv ℝ X x (P x)) (WithLp.toLp 2 z) := by
    have hO : ∀ᶠ y in 𝓝 (WithLp.toLp 2 z), y ∈ O := hReg.1.mem_nhds (hSub (hψ z hz))
    symm
    apply chartDivergence_chartPullbackVector ((hMed _ hO.self_of_nhds).differentiableAt (by simp))
      ?_ ((hSmooth _ (hψ z hz)).differentiableAt (by simp)) hWtan
    exact hO.mono fun y hy => ⟨(hMed y hy).differentiableAt (by simp), hSphere y hy, hReg.2.2.1 y hy⟩
  have hH : AEStronglyMeasurable (sphereDivergence W)
      ((μHE[n + 1] : Measure (LocalAmbient n)).restrict (X '' K)) := by
    apply ContinuousOn.aestronglyMeasurable_of_isCompact _ hKimg hKimg.measurableSet
    intro q hq
    exact (continuousAt_sphereDivergence_of_contDiffAt ((hW q hq).of_le (by simp))).continuousWithinAt
  have hBounds (i : Fin (n + 1)) (c : ℝ) (hc : c = a i ∨ c = b i) : a i ≤ c ∧ c ≤ b i := by
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, hab i⟩
    · exact ⟨hab i, le_rfl⟩
  refine integral_image_box_chartDivergence_eq_Hausdorff_flux
    (B := fun i _ => chartBoxCoordinateFlux X W a b i) hab hReg hSub hP hDiv hH ?_ ?_
  · intro i c hc y hy z
    have hz : z ∈ K := ⟨i.insertNth c y, insertNth_mem_Icc (hBounds i c hc) hy, rfl⟩
    have hWt : W (X z) ∈ LinearMap.range (fderiv ℝ X z).toLinearMap := by
      have hO : ∀ᶠ y in 𝓝 z, y ∈ O := hReg.1.mem_nhds (hSub hz)
      have hs : ∀ᶠ y in 𝓝 z, ‖X y‖ = 1 := hO.mono hSphere
      rw [range_fderiv_eq_sphereTangentPlane ((hMed _ (hSub hz)).differentiableAt (by simp)) hs
        (hReg.2.2.1 _ (hSub hz))]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hWtan _ hs.self_of_nhds)
    rw [chartBoxCoordinateFlux_comp_chart hReg hSub hz,
      fderiv_chartPullbackVector (hReg.2.2.1 _ (hSub hz)) hWt]
  · intro i c hc
    have hWC : ContinuousOn W (X '' K) :=
      fun q hq => (hW q hq).continuousAt.continuousWithinAt
    exact (integrableOn_chartCoordinateFace_flux (hBounds i c hc) hReg hSub hWC).1

/-- If a smooth tangent sphere field vanishes on every artificial side face, only
the two faces in the distinguished coordinate contribute to the box formula. -/
theorem integral_sphereDivergence_box_eq_flux_on_two_faces
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {W : LocalAmbient n → LocalAmbient n} {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hSphere : ∀ z ∈ O, ‖X z‖ = 1)
    (hW : ∀ q ∈ X '' (WithLp.toLp 2 '' Icc a b), ContDiffAt ℝ ∞ W q)
    (hWtan : ∀ q, ‖q‖ = 1 → ⟪q, W q⟫_ℝ = 0) (i : Fin (n + 1))
    (hSide : ∀ j ≠ i, ∀ q ∈ chartCoordinateFace X a b j (a j) ∪
      chartCoordinateFace X a b j (b j), W q = 0) :
    (∫ q in X '' (WithLp.toLp 2 '' Icc a b), sphereDivergence W q ∂μHE[n + 1]) =
        (∫ q in chartCoordinateFace X a b i (b i), chartBoxCoordinateFlux X W a b i q ∂μHE[n]) -
          ∫ q in chartCoordinateFace X a b i (a i), chartBoxCoordinateFlux X W a b i q ∂μHE[n] := by
  rw [integral_sphereDivergence_box_eq_flux hab hReg hSub hSphere hW hWtan]
  apply Finset.sum_eq_single i
  · intro j _ hj
    have hZero (c : ℝ) (hc : c = a j ∨ c = b j) :
        (∫ q in chartCoordinateFace X a b j c, chartBoxCoordinateFlux X W a b j q ∂μHE[n]) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro q hq
      have hh : q ∈ chartCoordinateFace X a b j (a j) ∪ chartCoordinateFace X a b j (b j) := by
        rcases hc with rfl | rfl
        · exact Or.inl hq
        · exact Or.inr hq
      rw [chartBoxCoordinateFlux, hSide j hj q hh, inner_zero_left]
    rw [hZero _ (Or.inl rfl), hZero _ (Or.inr rfl), sub_self]
  · simp

/-- A field that vanishes on the boundary faces has zero total divergence on the chart box. -/
theorem integral_sphereDivergence_box_eq_zero_of_zero_faces
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {W : LocalAmbient n → LocalAmbient n} {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hSphere : ∀ z ∈ O, ‖X z‖ = 1)
    (hW : ∀ q ∈ X '' (WithLp.toLp 2 '' Icc a b), ContDiffAt ℝ ∞ W q)
    (hWtan : ∀ q, ‖q‖ = 1 → ⟪q, W q⟫_ℝ = 0)
    (hFaces : ∀ i c, c = a i ∨ c = b i → EqOn W 0 (chartCoordinateFace X a b i c)) :
    (∫ q in X '' (WithLp.toLp 2 '' Icc a b), sphereDivergence W q ∂μHE[n + 1]) = 0 := by
  rw [integral_sphereDivergence_box_eq_flux hab hReg hSub hSphere hW hWtan]
  apply Finset.sum_eq_zero
  intro i _
  have hZero (c : ℝ) (hc : c = a i ∨ c = b i) :
      (∫ q in chartCoordinateFace X a b i c, chartBoxCoordinateFlux X W a b i q ∂μHE[n]) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rw [chartBoxCoordinateFlux, hFaces i c hc hy, Pi.zero_apply, inner_zero_left]
  rw [hZero _ (Or.inr rfl), hZero _ (Or.inl rfl), sub_self]

/-- Reilly's identity on a regular spherical chart box for a smooth, radially
constant extension. The sum contains the outward flux on all box faces. -/
theorem integral_sphereReilly_box_eq_flux
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {f : LocalAmbient n → ℝ} {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hSphere : ∀ z ∈ O, ‖X z‖ = 1)
    (hf : ∀ q ∈ X '' (WithLp.toLp 2 '' Icc a b), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ X '' (WithLp.toLp 2 '' Icc a b), ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) :
    (∫ q in X '' (WithLp.toLp 2 '' Icc a b),
      (Laplacian.laplacian f q) ^ 2 - sphereHessianSquared f q - (n : ℝ) * ‖gradient f q‖ ^ 2
        ∂μHE[n + 1]) =
      ∑ i : Fin (n + 1),
        ((∫ q in chartCoordinateFace X a b i (b i),
          chartBoxCoordinateFlux X (canonicalSphereReillyField f) a b i q ∂μHE[n]) -
          ∫ q in chartCoordinateFace X a b i (a i),
            chartBoxCoordinateFlux X (canonicalSphereReillyField f) a b i q ∂μHE[n]) := by
  have hK : IsCompact (WithLp.toLp 2 '' Icc a b : Set (LocalModel (n + 1))) :=
    isCompact_Icc.image ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous)
  have hMeas : MeasurableSet (X '' (WithLp.toLp 2 '' Icc a b)) :=
    (hK.image_of_continuousOn (hReg.2.1.continuousOn.mono hSub)).measurableSet
  have hdiv := integral_sphereDivergence_box_eq_flux hab hReg hSub hSphere
    (W := canonicalSphereReillyField f) (fun q hq => contDiffAt_canonicalSphereReillyField (hf q hq))
    (fun _ hq => inner_canonicalSphereReillyField_position hq)
  rw [← hdiv]
  apply setIntegral_congr_fun hMeas
  intro q hq
  obtain ⟨z, hz, rfl⟩ := hq
  exact (sphereDivergence_canonicalSphereReillyField (hSphere z (hSub hz))
    ((hf _ ⟨z, hz, rfl⟩).of_le (by simp)) (hE _ ⟨z, hz, rfl⟩)).symm

/-- The two outward fluxes on the minimal interface have the same tangential trace
and their second fundamental form terms cancel. -/
theorem sphereReillyFields_flux_opposite_normals
    {X ν : LocalModel n → LocalAmbient n} {f g : LocalAmbient n → ℝ} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (hmin : sphericalMeanCurvature X x = 0)
    (hf : ContDiffAt ℝ 2 f (X x)) (hg : ContDiffAt ℝ 2 g (X x))
    (hEf : ∀ᶠ y in 𝓝 (X x), fderiv ℝ f y y = 0)
    (hEg : ∀ᶠ y in 𝓝 (X x), fderiv ℝ g y y = 0)
    (hfg : f ∘ X =ᶠ[𝓝 x] g ∘ X) :
    ⟪canonicalSphereReillyField f (X x), ν x⟫_ℝ +
        ⟪canonicalSphereReillyField g (X x), -ν x⟫_ℝ =
      localLaplacian X (f ∘ X) x * (normalDerivative X ν f x + normalDerivative X (-ν) g x) -
        fderiv ℝ (normalDerivative X ν f + normalDerivative X (-ν) g) x
          (boundaryGradientCoordinate X f x) := by
  have hXd := hX.differentiableAt (by norm_num)
  have hg' := inner_canonicalSphereReillyField_eq_boundaryFlux hXd hs himm
    (isLocalUnitNormal_neg hν) hg hEg
  change ⟪canonicalSphereReillyField g (X x), -ν x⟫_ℝ = _ at hg'
  rw [inner_canonicalSphereReillyField_eq_boundaryFlux hXd hs himm hν hf hEf, hg']
  exact reillyBoundaryFlux_opposite_normals hX hs himm hν hmin hf hg hfg

end

end YauGap.Geometry
