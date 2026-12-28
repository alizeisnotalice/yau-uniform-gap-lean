module

public import YauGap.Limit.RescaledPoissonSequence
public import YauGap.Limit.RescaledHessianBound
public import YauGap.Limit.RescaledEnergy

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

variable {n : ℕ} {K : Set (E (n + 1))}

/-- Integrable genuine spherical volume data remain integrable after the exact Jacobian
change of variables in a compact regular coordinate window. -/
theorem SphereChartWindow.integrableOn_jacobian_comp (C : SphereChartWindow n)
    (hK : MeasurableSet K) {F : E (n + 2) → ℝ}
    (hF : IntegrableOn F (C.point '' K) (sphereVolume n)) :
    IntegrableOn (fun x => Area.jacobian C.point x * F (C.point x)) K := by
  have hSub : C.point '' K ⊆ unitSphere n := by
    rintro _ ⟨x, _, rfl⟩
    exact C.sphere_point x
  change Integrable F (((μHE[n + 1] : Measure (E (n + 2))).restrict (unitSphere n)).restrict
    (C.point '' K)) at hF
  rw [Measure.restrict_restrict_of_subset hSub,
    ← Area.map_chartMeasure C.regular hK (subset_univ K)] at hF
  have hMap := hF.comp_aemeasurable (Area.aemeasurable_chart C.regular hK (subset_univ K))
  have hJ : AEMeasurable (fun x => ENNReal.ofReal (Area.jacobian C.point x)) (volume.restrict K) :=
    ((Area.continuousOn_jacobian C.regular).mono (subset_univ K)).aemeasurable hK |>.ennreal_ofReal
  have h := (integrable_withDensity_iff_integrable_smul₀' hJ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 hMap
  refine h.congr ?_
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (Area.jacobian C.point x)).toReal • F (C.point x) =
      Area.jacobian C.point x * F (C.point x)
    have hNonneg : 0 ≤ Area.jacobian C.point x := Real.sqrt_nonneg _
    rw [ENNReal.toReal_ofReal hNonneg, smul_eq_mul]

private theorem continuousAt_sphereHessianSquared {f : E (n + 2) → ℝ} {q : E (n + 2)}
    (hf : ContDiffAt ℝ ∞ f q) : ContinuousAt (sphereHessianSquared f) q := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hDir (u v : E (n + 2)) :
      ContinuousAt (directionalDerivative (directionalDerivative f u) v) q :=
    (contDiffAt_directionalDerivative
      (contDiffAt_directionalDerivative hf (k := 1) (by simp) u) (k := 0) (by simp) v).continuousAt
  have hF : ContinuousAt (frameHessianSquared b f) q := by
    unfold frameHessianSquared
    exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => (hDir (b i) (b j)).pow 2
  have hg := (contDiffAt_sphereGradient_of_contDiffAt hf).continuousAt
  exact hF.sub (continuousAt_const.mul (hg.norm.pow 2))

theorem SphericalPoissonChartData.integrable_physicalHessianSquared
    (D : SphericalPoissonChartData n K) :
    Integrable (glueSphereRegions D.interface D.sides (sphereHessianSquared ∘ D.chambers))
      (sphereVolume n) := by
  rw [← sphereVolume_eq_twoSided D.hypersurface]
  exact integrableOn_glueSphereRegions D.hypersurface D.separation
    (fun s q hq => (continuousAt_sphereHessianSquared (D.smooth_chambers s q hq)).continuousWithinAt)

theorem SphericalPoissonChartData.integrableOn_physicalHessianSquared
    (D : SphericalPoissonChartData n K) :
    IntegrableOn (glueSphereRegions D.interface D.sides (sphereHessianSquared ∘ D.chambers))
      (D.chart.point '' K) (sphereVolume n) :=
  D.integrable_physicalHessianSquared.integrableOn

/-- The actual normalized chart density preserves the regular Hessian energy scale
of the spherical blow-up. No condition on area mass at the edge of the window is used. -/
theorem SphericalPoissonChartData.regularHessian_energy_le
    (D : SphericalPoissonChartData n K) (hK : IsCompact K)
    (hRad : ∀ s q, q ∈ closure (region D.interface D.sides s) →
      ∀ᶠ y in 𝓝 q, fderiv ℝ (D.chambers s) y y = 0)
    (v : E (n + 1)) {L : ℝ}
    (hD : ∀ x ∈ K, ‖D.unscaledDerivative x v‖ ≤ L)
    (hH : IntegrableOn (glueSphereRegions D.interface D.sides (sphereHessianSquared ∘ D.chambers))
      (D.chart.point '' K) (sphereVolume n)) :
    (∫ x in K, D.hess v x ^ 2 * D.density x) ≤ L ^ 4 * D.radius ^ ((3 : ℤ) - n) *
      ∫ q in D.chart.point '' K, glueSphereRegions D.interface D.sides (sphereHessianSquared ∘ D.chambers) q
        ∂sphereVolume n := by
  let H := glueSphereRegions D.interface D.sides (sphereHessianSquared ∘ D.chambers)
  let R := D.hess v
  let r := D.radius
  have hr := D.radius_pos
  have hμ : (sphereVolume n).restrict (D.chart.point '' K) =
      (μHE[n + 1] : Measure (E (n + 2))).restrict (D.chart.point '' K) :=
    Measure.restrict_restrict_of_subset (by
      rintro _ ⟨x, _, rfl⟩
      exact D.chart.sphere_point x)
  have hH' : Integrable H ((μHE[n + 1] : Measure (E (n + 2))).restrict (D.chart.point '' K)) := by
    rw [← hμ]
    exact hH
  have hTrans := Area.integral_image D.chart.regular hK.measurableSet (subset_univ K) hH'.aestronglyMeasurable
  have hJH : Integrable (fun x => Area.jacobian D.chart.point x * H (D.chart.point x))
      (volume.restrict K) := D.chart.integrableOn_jacobian_comp hK.measurableSet hH
  have hNorm (x : E (n + 1)) (hx : x ∈ K) :
      ‖fderiv ℝ D.chart.point x v‖ ≤ r * L := by
    rw [D.derivative_eq x, smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (hD x hx) hr.le
  have hPoint (x : E (n + 1)) (hx : x ∈ K) :
      R x ^ 2 ≤ (r * L) ^ 4 * H (D.chart.point x) := by
    let q := D.chart.point x
    let w := fderiv ℝ D.chart.point x v
    have hq : ‖q‖ = 1 := D.chart.sphere_point x
    have hw : ⟪q, w⟫_ℝ = 0 := by
      change ⟪D.chart.point x, fderiv ℝ D.chart.point x v⟫_ℝ = 0
      rw [real_inner_comm (fderiv ℝ D.chart.point x v) (D.chart.point x), ← D.chart.frame_point]
      exact D.chart.tangent_frame v q hq
    have hs (s : Bool) (hqS : q ∈ closure (region D.interface D.sides s)) :
        (roundHessian (D.chambers s) q w w) ^ 2 ≤ (r * L) ^ 4 * sphereHessianSquared (D.chambers s) q := by
      have hf : ContDiffAt ℝ 2 (D.chambers s) q := (D.smooth_chambers s q hqS).of_le (by simp)
      have hsec := roundHessian_directional_sq_le_sphereHessianSquared hq hw hf (hRad s q hqS)
      have hN : 0 ≤ sphereHessianSquared (D.chambers s) q := by
        obtain ⟨b, hb⟩ := exists_position_orthonormalFrame hq
        rw [sphereHessianSquared_eq_frame hf hb (hRad s q hqS)]
        unfold frameHessianSquared
        positivity
      exact hsec.trans (by
        rw [mul_comm ((r * L) ^ 4)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hNorm x hx) 4) hN)
    classical
    by_cases hside : q ∈ region D.interface D.sides false
    · simpa [R, H, SphericalPoissonChartData.hess, SphereChartWindow.regularHessianDirectional,
        glueSphereRegions, q, w, hside] using hs false (subset_closure hside)
    · have hside' : q ∈ closure (region D.interface D.sides true) := by
        by_cases hface : q ∈ D.interface
        · rw [D.separation.region_closure D.hypersurface true]
          exact Or.inr hface
        · have hUnion : q ∈ region D.interface D.sides false ∪ region D.interface D.sides true := by
            rw [region_union]
            exact ⟨mem_sphere_zero_iff_norm.mpr hq, hface⟩
          exact subset_closure (hUnion.resolve_left hside)
      simpa [R, H, SphericalPoissonChartData.hess, SphereChartWindow.regularHessianDirectional,
        glueSphereRegions, q, w, hside] using hs true hside'
  let C := (r * L) ^ 4 * (r ^ (n + 1))⁻¹
  have hUpper : Integrable (fun x => C * (Area.jacobian D.chart.point x * H (D.chart.point x)))
      (volume.restrict K) := hJH.const_mul C
  change (∫ x in K, R x ^ 2 * D.density x) ≤ _
  calc
    _ ≤ ∫ x in K, C * (Area.jacobian D.chart.point x * H (D.chart.point x)) := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (le_of_lt
          (mul_pos (inv_pos.mpr (pow_pos hr _)) (Area.jacobian_pos D.chart.regular (mem_univ x))))
      · exact hUpper
      · filter_upwards [ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hK.measurableSet] with x hx
        have hg : 0 ≤ D.density x := mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))
          (Real.sqrt_nonneg _)
        refine (mul_le_mul_of_nonneg_right (hPoint x hx) hg).trans_eq ?_
        unfold C SphericalPoissonChartData.density
        ring
    _ = _ := by
      rw [integral_const_mul, ← hTrans, ← hμ]
      congr 1
      dsimp only [C]
      have he : r ^ ((3 : ℤ) - n) = r ^ 4 * (r ^ (n + 1))⁻¹ := by
        rw [show (3 : ℤ) - n = 4 - ((n + 1 : ℕ) : ℤ) by omega, zpow_sub₀ hr.ne',
          zpow_natCast, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, div_eq_mul_inv]
      rw [he]
      ring

/-- The selected physical energy control implies that the unweighted regular
directional Hessian energy vanishes in the coordinate patch. -/
theorem SphericalPoissonChartData.hess_energy_tendsto_of_physical
    (D : ℕ → SphericalPoissonChartData n K) (hK : IsCompact K)
    (hDensity : TendstoUniformlyOn (fun i => (D i).density) (fun _ => 1) atTop K)
    (hRad : ∀ i s q, q ∈ closure (region (D i).interface (D i).sides s) →
      ∀ᶠ y in 𝓝 q, fderiv ℝ ((D i).chambers s) y y = 0)
    (hScaled : Tendsto (fun i => (D i).radius ^ ((3 : ℤ) - n) *
      ∫ q in (D i).chart.point '' K, glueSphereRegions (D i).interface (D i).sides
        (sphereHessianSquared ∘ (D i).chambers) q ∂sphereVolume n) atTop (𝓝 0))
    (v : E (n + 1)) {L : ℝ}
    (hD : ∀ᶠ i in atTop, ∀ x ∈ K, ‖(D i).unscaledDerivative x v‖ ≤ L) :
    Tendsto (fun i => ∫ x in K, (D i).hess v x ^ 2) atTop (𝓝 0) := by
  have hLow : ∀ᶠ i in atTop, ∀ᵐ x ∂(volume : Measure (E (n + 1))).restrict K,
      (1 / 2 : ℝ) ≤ (D i).density x := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDensity (1 / 2) (by norm_num)] with i hi
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hK.measurableSet] with x hx
    have he := hi x hx
    rw [Real.dist_eq] at he
    exact (by linarith [(abs_lt.mp he).2] : (1 / 2 : ℝ) ≤ (D i).density x)
  have hInt (i : ℕ) : Integrable (fun x => (D i).hess v x ^ 2 * (D i).density x)
      ((volume : Measure (E (n + 1))).restrict K) :=
    IntegrableOn.mul_continuous_chart hK
      ((D i).chart.integrableOn_regularHessianDirectional_pow (D i).hypersurface (D i).separation
        hK (D i).smooth_chambers v 2) (D i).smooth_density.continuous
  refine integral_sq_tendsto_zero_of_density_ge (c := (1 / 2 : ℝ)) (by norm_num) hLow
    (Eventually.of_forall hInt) ?_
  apply squeeze_zero' (g := fun i => L ^ 4 * ((D i).radius ^ ((3 : ℤ) - n) *
    ∫ q in (D i).chart.point '' K, glueSphereRegions (D i).interface (D i).sides
      (sphereHessianSquared ∘ (D i).chambers) q ∂sphereVolume n))
  · exact Eventually.of_forall fun i => integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (le_of_lt (mul_pos
        (inv_pos.mpr (pow_pos (D i).radius_pos _))
        (Area.jacobian_pos (D i).chart.regular (mem_univ x))))
  · filter_upwards [hD] with i hi
    simpa only [mul_assoc] using (D i).regularHessian_energy_le hK (hRad i) v hi (D i).integrableOn_physicalHessianSquared
  · simpa only [mul_zero] using hScaled.const_mul (L ^ 4)

end YauGap.Limit
