module

public import YauGap.Limit.RescaledPhysicalData
public import YauGap.Limit.RescaledPoissonContradiction
public import YauGap.Limit.RescaledSamplingSequence

@[expose] public noncomputable section

open scoped BigOperators ContDiff ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

/-- The local contradiction in physical variables, after selection of the centers.
The stereographic charts, normalized areas, test functions, uniform limits, and
compact weak limit are all constructed from the physical quantities. -/
theorem no_selected_sphericalPoisson_blowup {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (hn : 1 ≤ n)
    (D : ℕ → SphericalPoissonData n) (p : ℕ → E (n + 2)) (hp : ∀ i, ‖p i‖ = 1)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r atTop (𝓝 0))
    (hSource : ∀ i, ∀ᵐ q ∂surfaceMeasure (D i).interface, q ∈ ball (p i) (15 * θ * r i) →
      (D i).charge q = ((D i).areaFactor / (D i).normalization) * (D i).V q)
    {L : ℝ≥0} (hLipw : ∀ᶠ i in atTop, LipschitzOnWith (L / (r i).toNNReal) (D i).value
      (ball (p i) (15 * θ * r i) ∩ unitSphere n))
    (hLipV : ∀ᶠ i in atTop, LipschitzOnWith (L / (r i).toNNReal) (D i).V
      (ball (p i) (15 * θ * r i) ∩ unitSphere n))
    {R : ℝ} (hValues : ∀ᶠ i in atTop, ∀ q ∈ ball (p i) (15 * θ * r i) ∩ unitSphere n,
      ‖(D i).value q‖ ≤ R ∧ ‖(D i).V q‖ ≤ R ∧ 1 / 2 ≤ (D i).V q)
    (hEnergy : Tendsto (fun i => (r i) ^ ((3 : ℤ) - n) *
      ∫ q in ball (p i) (15 * θ * r i), (D i).hessianEnergyDensity q ∂sphereVolume n) atTop (𝓝 0))
    (C : ℝ≥0) (hUpper : ∀ᶠ i in atTop, (D i).area (ball (p i) (15 * θ * r i)) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal ((D i).normalization * (r i) ^ (n - 1)))
    (m : ℝ≥0∞) (hm : 0 < m) (hLower : ∀ᶠ i in atTop,
      m * ENNReal.ofReal ((D i).normalization * (r i) ^ (n - 1)) ≤
        (D i).area (closedBall (p i) (5 * θ * r i)))
    (b ε : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hε : ∀ k, 0 < ε k)
    (hb₀ : Tendsto b atTop (𝓝 0)) (hε₀ : Tendsto ε atTop (𝓝 0))
    (d : ℕ → E (n + 2) → ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hRadius : ∀ᶠ i in atTop, ∀ q ∈ ball (p i) (15 * θ * r i) ∩ unitSphere n, γ * r i ≤ d i q)
    (Ebad : ℕ → ℕ → Set (E (n + 2))) (hEbad : ∀ i k, MeasurableSet (Ebad i k))
    (hPhysical : ∀ k, ∀ᶠ i in atTop, ∀ᵐ q ∂surfaceMeasure (D i).interface,
      q ∈ ball (p i) (15 * θ * r i) →
      (∃ y ∈ unitSphere n, ∃ z ∈ unitSphere n,
        y ∈ ball q (c * b k * d i q) ∧ z ∈ ball q (c * b k * d i q) ∧
          ε k * b k < (D i).value y - (D i).value z) → q ∈ Ebad i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C₀ : ℝ≥0∞) (hC₀fin : C₀ ≠ ⊤)
    (hBudget : ∀ᶠ i in atTop,
      (∑ k ∈ Finset.range (N i), (D i).area (Ebad i k ∩ ball (p i) (15 * θ * r i))) ≤
        C₀ * ENNReal.ofReal ((D i).normalization * (r i) ^ (n - 1))) : False := by
  let K := jointOuterBall n θ
  let U := jointInnerBall n θ
  let W := ball (0 : E (n + 1)) (12 * θ)
  let K₀ := closedBall (0 : E (n + 1)) (6 * θ)
  let S i := ball (p i) (15 * θ * r i)
  have hKW : K ⊆ W := closedBall_subset_ball (by linarith)
  have hUK : U ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hK₀U : K₀ ⊆ U := closedBall_subset_ball (by linarith)
  let p₀ := p 0
  obtain ⟨A₀, hA₀, hA₀onto⟩ := exists_sphericalCoordinateIsometry (hp 0)
  choose B hB using fun i => exists_sphere_isometry_map (hp 0) (hp i)
  let A i := (B i).toLinearIsometry.comp A₀
  have hA (i : ℕ) : (∀ x, ⟪p i, A i x⟫_ℝ = 0) ∧
      (∀ z : (ℝ ∙ (-(p i)))ᗮ, ∃ x, A i x = z.val) :=
    rotated_tangentFrame hA₀ hA₀onto (B i) (hB i)
  let X := sphericalCoordinateChart p₀ A₀
  have hX : ContDiff ℝ 2 X := (contDiff_sphericalCoordinateChart p₀ A₀).of_le (by simp)
  have hXzero (v : E (n + 1)) : ‖fderiv ℝ X 0 v‖ = ‖v‖ := by
    change ‖fderiv ℝ (sphericalCoordinateChart p₀ A₀) 0 v‖ = ‖v‖
    rw [(hasFDerivAt_sphericalCoordinateChart_zero p₀ A₀).fderiv]
    exact A₀.norm_map v
  let G i := SphereChartWindow.stereographic (hp i) (hA i).1 (hA i).2 (hr i).ne'
  have hWImage (i : ℕ) : (G i).point '' W ⊆ S i := by
    have hSub := sphericalCoordinateChart_image_closedBall_subset_chord (hp i) (hA i).1
      (hr i) (show 0 ≤ 12 * θ by positivity)
    exact (Set.image_mono ball_subset_closedBall).trans
      (hSub.trans (closedBall_subset_ball (by nlinarith [mul_pos hθ (hr i)])))
  have hMap (i : ℕ) : MapsTo (G i).point W (S i ∩ unitSphere n) :=
    fun x hx => ⟨hWImage i ⟨x, hx, rfl⟩, (G i).sphere_point x⟩
  have hKImage (i : ℕ) : (G i).point '' K ⊆ S i :=
    (Set.image_mono hKW).trans (hWImage i)
  let Q i := (D i).toChart (G i) (hr i) (hKImage i) (hSource i)
  have hPoint (i : ℕ) : (Q i).chart.point = fun x => B i (X (r i • x)) := by
    funext x
    have he := congrFun (sphericalCoordinateChart_comp_isometry p₀ A₀ (B i).toLinearIsometry) (r i • x)
    change sphericalCoordinateChart (p i) (A i) (r i • x) = B i (X (r i • x))
    have hb : (B i).toLinearIsometry p₀ = p i := hB i
    rw [hb] at he
    exact he.symm
  have hValue (i : ℕ) : (Q i).value = (D i).value ∘ (G i).point :=
    (D i).toChart_value (G i) (hr i) (hKImage i) (hSource i)
  have hGlobeLip := SphericalPoissonChartData.lipschitzOn_chart_eventually Q (hX.of_le (by norm_num))
    hXzero (fun i => (B i).toLinearIsometry) hPoint isBounded_ball (convex_ball _ _) hr₀ (W := W)
  have hChartLip : ∀ᶠ i in atTop,
      LipschitzOnWith (L * 2) (Q i).value W ∧ LipschitzOnWith (L * 2) (Q i).V W := by
    filter_upwards [hGlobeLip, hLipw, hLipV] with i hG hw hv
    let radiusNN : ℝ≥0 := ⟨2 * r i, mul_nonneg (by norm_num) (hr i).le⟩
    have hConst : (L / (r i).toNNReal) * radiusNN = L * 2 := by
      apply NNReal.eq
      change (L : ℝ) / ((r i).toNNReal : ℝ) * (2 * r i) = (L : ℝ) * 2
      rw [Real.coe_toNNReal _ (hr i).le]
      field_simp [(hr i).ne']
    rw [← hConst, hValue i]
    exact ⟨hw.comp hG (hMap i), hv.comp hG (hMap i)⟩

  have hChartValues : ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖(Q i).value x‖ ≤ R ∧ ‖(Q i).V x‖ ≤ R ∧ 1 / 2 ≤ (Q i).V x := by
    filter_upwards [hValues] with i hi x hx
    rw [hValue i]
    exact hi ((G i).point x) (hMap i (hKW hx))
  have hChartEnergy : Tendsto (fun i => (r i) ^ ((3 : ℤ) - n) *
      ∫ q in (Q i).chart.point '' K, (D i).hessianEnergyDensity q ∂sphereVolume n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEnergy ?_ ?_
    · intro i
      exact mul_nonneg (zpow_nonneg (hr i).le _) (integral_nonneg_of_ae (ae_restrict_of_ae
        (D i).ae_hessianEnergyDensity_nonneg))
    · intro i
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set
        (Q i).integrable_physicalHessianSquared.integrableOn (ae_restrict_of_ae
          (D i).ae_hessianEnergyDensity_nonneg) (Eventually.of_forall (hKImage i))) (zpow_nonneg (hr i).le _)
  have hChartUpper : ∀ᶠ i in atTop, (Q i).measure K ≤ (C : ℝ≥0∞) := by
    filter_upwards [hUpper] with i hi
    refine (Q i).measure_outer_le_of_physical hθ.le (hp i) (hA i).1 rfl ?_
    exact (mul_le_mul_right (measure_mono (closedBall_subset_ball
      (by change 11 * θ * r i < 15 * θ * r i; nlinarith [mul_pos hθ (hr i)]))) _).trans hi
  have hSmall : ∀ᶠ i in atTop, (5 * θ * r i) ^ 2 ≤ 1 := by
    have hLim : Tendsto (fun i => (5 * θ * r i) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hr₀ : Tendsto (fun i => 5 * θ * r i) atTop (𝓝 (5 * θ * 0))).pow 2
    exact (hLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hi => hi.le
  have hChartLower : ∀ᶠ i in atTop, m ≤ (Q i).measure K₀ := by
    filter_upwards [hSmall, hLower] with i hi hl
    exact (Q i).measure_closedBall_six_ge_of_physical hθ (hp i) (hA i).1 (hA i).2 rfl hi hl
  let a := c * γ / 4
  have ha : 0 < a := by positivity
  let t k := a * b k
  let ε' k := ε k / a
  let ρ i k q := c * b k * d i q
  have hMarg (i k : ℕ) (x : E (n + 1)) (hx : x ∈ U)
      (hdi : ∀ q ∈ S i ∩ unitSphere n, γ * r i ≤ d i q) :
      (2 * r i) * t k < ρ i k ((G i).point x) := by
    have hd := hdi _ (hMap i (hKW (hUK hx)))
    have hρ : c * b k * (γ * r i) ≤ ρ i k ((G i).point x) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hc.le (hb k).le)
    refine lt_of_lt_of_le ?_ hρ
    have hpos := mul_pos (mul_pos hc (hb k)) (mul_pos hγ (hr i))
    change (2 * r i) * (c * γ / 4 * b k) < c * b k * (γ * r i)
    linarith only [show (2 * r i) * (c * γ / 4 * b k) = (c * b k * (γ * r i)) / 2 by ring, hpos]
  have hThreshold (k : ℕ) : ε' k * t k = ε k * b k := by
    dsimp only [ε', t]
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
  have hPhysicalQ : ∀ k, ∀ᶠ i in atTop, ∀ᵐ q ∂surfaceMeasure (Q i).interface,
      q ∈ (Q i).chart.point '' U →
      (∃ y ∈ (Q i).chart.point '' jointInnerBall n θ,
        ∃ z ∈ (Q i).chart.point '' jointInnerBall n θ,
          y ∈ ball q (ρ i k q) ∧ z ∈ ball q (ρ i k q) ∧
          ε' k * t k < glueSphereRegions (Q i).interface (Q i).sides (Q i).chambers y -
            glueSphereRegions (Q i).interface (Q i).sides (Q i).chambers z) → q ∈ Ebad i k := by
    intro k
    filter_upwards [hPhysical k] with i hi
    filter_upwards [hi] with q hq hqG hOsc
    refine hq (hWImage i (Set.image_mono (hUK.trans hKW) hqG)) ?_
    rcases hOsc with ⟨y, hy, z, hz, hyq, hzq, hDiff⟩
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', rfl⟩ := hz
    have hyS : (G i).point x ∈ unitSphere n := (G i).sphere_point x
    have hzS : (G i).point x' ∈ unitSphere n := (G i).sphere_point x'
    refine ⟨_, hyS, _, hzS, hyq, hzq, ?_⟩
    change ε' k * t k < (Q i).value x - (Q i).value x' at hDiff
    simpa only [hThreshold k, hValue i, Function.comp_apply] using hDiff
  have hBudgetQ : ∀ᶠ i in atTop,
      ENNReal.ofReal (Q i).areaFactor *
        (∑ k ∈ Finset.range (N i), surfaceMeasure (Q i).interface (Ebad i k ∩ S i)) ≤
          C₀ * ENNReal.ofReal ((Q i).normalization * (Q i).radius ^ (n - 1)) := by
    filter_upwards [hBudget] with i hi
    change ENNReal.ofReal (D i).areaFactor *
      (∑ k ∈ Finset.range (N i), surfaceMeasure (D i).interface (Ebad i k ∩ ball (p i) (15 * θ * r i))) ≤
        C₀ * ENNReal.ofReal ((D i).normalization * (r i) ^ (n - 1))
    simpa only [SphericalPoissonData.area, Measure.smul_apply, smul_eq_mul, Finset.mul_sum] using hi
  obtain ⟨Bad, hBad, hBadBudget⟩ := exists_rotated_chart_sampling_exceptions hθ Q
    (hX.of_le (by norm_num)) hXzero (fun i => (B i).toLinearIsometry) hPoint hr₀ isOpen_ball subset_rfl
    t ε' ρ Ebad hEbad (fun k => hRadius.mono fun i hi x hx => hMarg i k x hx hi) hPhysicalQ S hKImage N C₀ hBudgetQ
  have hAll := hChartLip.and (hChartValues.and hChartUpper)
  obtain ⟨i₀, hAll⟩ := eventually_atTop.mp hAll
  let j (i : ℕ) := i + i₀
  have hj : Tendsto j atTop atTop := tendsto_add_atTop_nat i₀
  have good (i : ℕ) := hAll (j i) (by exact Nat.le_add_left _ _)
  let e : sphere (0 : E (n + 1)) 1 := ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one 0)⟩
  exact no_local_blowup_of_rotated_sphericalPoisson hθ hn (Q ∘ j) e hX
    (sphericalCoordinateChart_gram_zero _ _)
    (fun x => (regular_sphericalCoordinateChart (hp 0) hA₀).2.2.1 x (mem_univ _))
    (fun x => mem_sphere_zero_iff_norm.mp (sphericalCoordinateChart_mem_sphere (hp 0) hA₀ x)) hXzero
    (fun i => (B (j i)).toLinearIsometry) (fun i => hPoint (j i)) (hr₀.comp hj) isOpen_ball hKW
    (fun i => (good i).1.1) (fun i => (good i).1.2) (fun i x hx => ((good i).2.1 x hx).1)
    (fun i x hx => ((good i).2.1 x hx).2.1) (fun i x hx => ((good i).2.1 x hx).2.2)
    (fun i s q _ => Eventually.of_forall fun y => (D (j i)).toChart_differentiation_radial
      (G (j i)) (hr (j i)) (hKImage (j i)) (hSource (j i)) s y) (hChartEnergy.comp hj)
    isOpen_ball subset_rfl (isCompact_closedBall _ _) hK₀U C (fun i => (good i).2.2)
    m hm (hj.eventually hChartLower) t ε' (fun k => mul_pos ha (hb k)) (fun k => div_pos (hε k) ha)
    (by simpa [t] using tendsto_const_nhds.mul hb₀)
    (by simpa [ε'] using hε₀.div_const a) (fun i k => Bad (j i) k)
    (fun k => hj.eventually (hBad k)) (N ∘ j) (hN.comp hj) C₀ hC₀fin (hj.eventually hBadBudget)

end YauGap.Limit
