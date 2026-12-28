module

public import YauGap.Limit.PoissonDirectional
public import YauGap.Limit.RescaledChartWindow
public import YauGap.Limit.RescaledWeightedChart
public import YauGap.Limit.RescaledSecondJet

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Limit

open Geometry Harmonic Separation

variable {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}

def SphereChartWindow.pullbackValue (C : SphereChartWindow n) (M : Set (E (n + 2)))
    (c : Round n → Bool) (f : Bool → E (n + 2) → ℝ) (x : E (n + 1)) : ℝ :=
  glueSphereRegions M c f (C.point x)

def SphereChartWindow.pullbackDirectional (C : SphereChartWindow n) (M : Set (E (n + 2)))
    (c : Round n → Bool) (f : Bool → E (n + 2) → ℝ) (v x : E (n + 1)) : ℝ :=
  glueSphereRegions M c (fun s q => fderiv ℝ (f s) q (fderiv ℝ C.point x v)) (C.point x)

private theorem aeStronglyMeasurable_glueSphereRegions
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s x, x ∈ closure (region M c s) → ContinuousAt (f s) x) :
    AEStronglyMeasurable (glueSphereRegions M c f) (sphereVolume n) := by
  rw [← sphereVolume_eq_twoSided hM]
  exact (integrableOn_glueSphereRegions hM hc (fun s x hx => (hf s x hx).continuousWithinAt)).aestronglyMeasurable

/-- The genuine first weak derivative pulled back from the sphere into a closed
coordinate window, tested against the full coordinate Jacobian. -/
theorem SphereChartWindow.firstDirectional_weighted (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M)
    (v : E (n + 1)) {K : Set (E (n + 1))} (hK : IsCompact K)
    {ψ : E (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : tsupport ψ ⊆ K) :
    (let J := Area.jacobian C.point
     ∫ x in K, C.pullbackDirectional M c f v x * ψ x * J x +
      C.pullbackValue M c f x * (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v)) = 0 := by
  have hKO : C.point '' K ⊆ C.domain := by
    rintro _ ⟨x, _, rfl⟩
    exact C.domain_point x
  obtain ⟨φ, hφ, _, hφY, hφO⟩ := exists_ambient_chartTest hK C.smooth_point.continuous
    C.open_domain hKO C.smooth_coord C.coord_point C.point_coord hψ hψK
  obtain ⟨W, hW, hWT, hWear⟩ := exists_ambient_chartFrame (hK.image C.smooth_point.continuous)
    C.open_domain hKO (C.smooth_frame v) (C.tangent_frame v)
  have hframe (x : E (n + 1)) (hx : x ∈ K) :
      W ∘ C.point =ᶠ[𝓝 x] fun y => fderiv ℝ C.point y v := by
    have h := (C.smooth_point.continuous.continuousAt (x := x)).tendsto.eventually
      (hWear (C.point x) ⟨x, hx, rfl⟩)
    exact h.mono fun y hy => hy.trans (C.frame_point v y)
  let p (s : Bool) (q : E (n + 2)) := fderiv ℝ (f s) q (W q)
  have hp (s : Bool) (q : E (n + 2)) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (p s) q :=
    ((hf s q hq).fderiv_right (by simp)).clm_apply hW.contDiffAt
  have h := integral_sphere_directional_pullback C.smooth_point C.regular hK (subset_univ K)
    C.sphere_point hW v hframe hφ hφY hφO
    (aeStronglyMeasurable_glueSphereRegions hM hc (fun s q hq => (hf s q hq).continuousAt))
    (aeStronglyMeasurable_glueSphereRegions hM hc (fun s q hq => (hp s q hq).continuousAt))
  have hzero := sphereDirectionalStokes_first hM hc hf htrace hW hWT hφ
  refine (integral_congr_ae ?_).trans (h.symm.trans hzero)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hK.measurableSet] with x hx
  have hw : W (C.point x) = fderiv ℝ C.point x v := (hframe x hx).self_of_nhds
  change C.pullbackDirectional M c f v x * ψ x * Area.jacobian C.point x +
    C.pullbackValue M c f x * _ =
      glueSphereRegions M c p (C.point x) * ψ x * Area.jacobian C.point x +
        glueSphereRegions M c f (C.point x) * _
  have heq : C.pullbackDirectional M c f v x = glueSphereRegions M c p (C.point x) := by
    classical
    by_cases hs : C.point x ∈ region M c false <;>
      simp [SphereChartWindow.pullbackDirectional, glueSphereRegions, p, hs, hw]
  rw [heq, SphereChartWindow.pullbackValue]

/-- Dividing the test by the positive chart density gives the first weak derivative
in Euclidean volume, with the chart divergence term canceled exactly. -/
theorem SphereChartWindow.firstDirectional_euclidean (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M)
    (v : E (n + 1)) {K : Set (E (n + 1))} (hK : IsCompact K)
    {φ : E (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ K) :
    (∫ x in K, C.pullbackDirectional M c f v x * φ x +
      C.pullbackValue M c f x * fderiv ℝ φ x v) = 0 := by
  let J := Area.jacobian C.point
  let ψ : E (n + 1) → ℝ := fun x => φ x / J x
  have hJ : ContDiff ℝ ∞ J := contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_inducedVolumeDensity C.smooth_point.contDiffAt (C.regular.2.2.1 x (mem_univ x))
  have hJ₀ (x : E (n + 1)) : J x ≠ 0 := (Area.jacobian_pos C.regular (mem_univ x)).ne'
  have hψ : ContDiff ℝ ∞ ψ := hφ.div hJ hJ₀
  have hψK : tsupport ψ ⊆ K :=
    (closure_mono (show support ψ ⊆ support φ from fun x hx hx₀ => hx (by simp [ψ, hx₀]))).trans hφK
  have hψJ : ψ * J = φ := funext fun x => div_mul_cancel₀ _ (hJ₀ x)
  have hD (x : E (n + 1)) :
      fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v = fderiv ℝ φ x v := by
    have h := congrArg (fun L : E (n + 1) →L[ℝ] ℝ => L v)
      (((hψ.differentiable (by simp) x).hasFDerivAt.mul
        (hJ.differentiable (by simp) x).hasFDerivAt).fderiv)
    change fderiv ℝ (ψ * J) x v = _ at h
    rw [hψJ] at h
    simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm, add_comm] using h.symm
  refine (integral_congr_ae ?_).trans (C.firstDirectional_weighted hM hc hf htrace v hK hψ hψK)
  exact Eventually.of_forall fun x => by
    change C.pullbackDirectional M c f v x * φ x + C.pullbackValue M c f x * fderiv ℝ φ x v =
      C.pullbackDirectional M c f v x * ψ x * J x + C.pullbackValue M c f x *
        (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v)
    rw [hD, mul_assoc, show ψ x * J x = φ x from congrFun hψJ x]

def SphereChartWindow.pullbackSecondDirectional (C : SphereChartWindow n) (M : Set (E (n + 2)))
    (c : Round n → Bool) (f : Bool → E (n + 2) → ℝ) (v x : E (n + 1)) : ℝ :=
  glueSphereRegions M c (fun s _ => localSecond (f s ∘ C.point) x v v) (C.point x)

private theorem SphereChartWindow.directional_second_comp (C : SphereChartWindow n)
    {x v : E (n + 1)} {W : E (n + 2) → E (n + 2)}
    (hW : ContDiff ℝ ∞ W) (hframe : W ∘ C.point =ᶠ[𝓝 x] fun y => fderiv ℝ C.point y v)
    {f : E (n + 2) → ℝ} (hf : ContDiffAt ℝ ∞ f (C.point x)) :
    fderiv ℝ (fun q => fderiv ℝ f q (W q)) (C.point x) (W (C.point x)) =
      localSecond (f ∘ C.point) x v v := by
  let p := fun q => fderiv ℝ f q (W q)
  have hp : ContDiffAt ℝ ∞ p (C.point x) := (hf.fderiv_right (by simp)).clm_apply hW.contDiffAt
  have hc := C.smooth_point.differentiable (by simp)
  have h₁ := (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have heq : p ∘ C.point =ᶠ[𝓝 x] directionalDerivative (f ∘ C.point) v := by
    filter_upwards [hframe, hc.continuous.continuousAt.tendsto.eventually h₁] with y hy hyf
    change fderiv ℝ f (C.point y) (W (C.point y)) = fderiv ℝ (f ∘ C.point) y v
    rw [show W (C.point y) = fderiv ℝ C.point y v from hy,
      fderiv_comp y (hyf.differentiableAt (by norm_num)) (hc y), ContinuousLinearMap.comp_apply]
  have h := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hp.differentiableAt (by simp)) (hc x)] at h
  have hv := DFunLike.congr_fun h v
  change fderiv ℝ p (C.point x) (fderiv ℝ C.point x v) =
    directionalDerivative (directionalDerivative (f ∘ C.point) v) v x at hv
  rw [directionalDerivative_eq_second
    ((hf.comp x C.smooth_point.contDiffAt).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))] at hv
  rw [show W (C.point x) = fderiv ℝ C.point x v from hframe.self_of_nhds]
  exact hv

/-- The second directional equation in actual spherical coordinates, with the
area integral over precisely the physical image of the coordinate window. -/
theorem SphereChartWindow.secondDirectional_weighted (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {G : Lp ℝ 2 (surfaceMeasure M)} {u : sphereMeanZeroSpace n} (hu : IsSpherePoissonJet G u)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M)
    (hgradient : glueSphereRegions M c (roundGradient ∘ f)
      =ᵐ[sphereVolume n] (sideGradientL2 (unitSphere n) u.val : E (n + 2) → E (n + 2)))
    (v : E (n + 1)) {K : Set (E (n + 1))} (hK : IsCompact K)
    {ψ : E (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : tsupport ψ ⊆ K) :
    (let J := Area.jacobian C.point
     ∫ x in K, C.pullbackSecondDirectional M c f v x * ψ x * J x +
      C.pullbackDirectional M c f v x * (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v)) =
      ∫ q in C.point '' K, ψ (C.coord q) *
        (G q * ⟪fderiv ℝ C.point (C.coord q) v, outwardSphereNormal M c q⟫_ℝ ^ 2)
          ∂surfaceMeasure M := by
  have hKO : C.point '' K ⊆ C.domain := by
    rintro _ ⟨x, _, rfl⟩
    exact C.domain_point x
  obtain ⟨φ, hφ, _, hφY, hφO⟩ := exists_ambient_chartTest hK C.smooth_point.continuous
    C.open_domain hKO C.smooth_coord C.coord_point C.point_coord hψ hψK
  obtain ⟨W, hW, hWT, hWear⟩ := exists_ambient_chartFrame (hK.image C.smooth_point.continuous)
    C.open_domain hKO (C.smooth_frame v) (C.tangent_frame v)
  have hframe (x : E (n + 1)) (hx : x ∈ K) :
      W ∘ C.point =ᶠ[𝓝 x] fun y => fderiv ℝ C.point y v := by
    have h := (C.smooth_point.continuous.continuousAt (x := x)).tendsto.eventually
      (hWear (C.point x) ⟨x, hx, rfl⟩)
    exact h.mono fun y hy => hy.trans (C.frame_point v y)
  let p (s : Bool) (q : E (n + 2)) := fderiv ℝ (f s) q (W q)
  let H (s : Bool) (q : E (n + 2)) := fderiv ℝ (p s) q (W q)
  have hp (s : Bool) (q : E (n + 2)) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (p s) q :=
    ((hf s q hq).fderiv_right (by simp)).clm_apply hW.contDiffAt
  have hH (s : Bool) (q : E (n + 2)) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (H s) q :=
    ((hp s q hq).fderiv_right (by simp)).clm_apply hW.contDiffAt
  have hPush := integral_sphere_directional_pullback C.smooth_point C.regular hK (subset_univ K)
    C.sphere_point hW v hframe hφ hφY hφO
    (aeStronglyMeasurable_glueSphereRegions hM hc (fun s q hq => (hp s q hq).continuousAt))
    (aeStronglyMeasurable_glueSphereRegions hM hc (fun s q hq => (hH s q hq).continuousAt))
  have hGeometric := sphereDirectionalStokes_second hM hc hu hf htrace hgradient hW hWT hφ
  refine (integral_congr_ae ?_).trans (hPush.symm.trans (hGeometric.trans ?_))
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hK.measurableSet] with x hx
    have hw : W (C.point x) = fderiv ℝ C.point x v := (hframe x hx).self_of_nhds
    have hP : C.pullbackDirectional M c f v x = glueSphereRegions M c p (C.point x) := by
      classical
      by_cases hs : C.point x ∈ region M c false <;>
        simp [SphereChartWindow.pullbackDirectional, glueSphereRegions, p, hs, hw]
    have hS : C.pullbackSecondDirectional M c f v x = glueSphereRegions M c H (C.point x) := by
      classical
      by_cases hs : C.point x ∈ region M c false
      · have he := C.directional_second_comp hW (hframe x hx)
          (hf false (C.point x) (subset_closure hs))
        simpa [SphereChartWindow.pullbackSecondDirectional, glueSphereRegions, H, p, hs] using he.symm
      · have hs' : C.point x ∈ closure (region M c true) := by
          by_cases hface : C.point x ∈ M
          · rw [hc.region_closure hM true]
            exact Or.inr hface
          · have hBoth : C.point x ∈ region M c false ∪ region M c true := by
              rw [region_union]
              exact ⟨by simpa [Round, unitSphere, Metric.mem_sphere] using C.sphere_point x, hface⟩
            exact subset_closure (hBoth.resolve_left hs)
        have he := C.directional_second_comp hW (hframe x hx) (hf true (C.point x) hs')
        simpa [SphereChartWindow.pullbackSecondDirectional, glueSphereRegions, H, p, hs] using he.symm
    rw [hP, hS]
  · have hZero : ∀ᵐ q ∂surfaceMeasure M, q ∉ C.point '' K →
        φ q * (G q * ⟪W q, outwardSphereNormal M c q⟫_ℝ ^ 2) = 0 := by
      filter_upwards [ae_restrict_mem (μ := (μHE[n] : Measure (E (n + 2)))) hM.1.measurableSet]
        with q hq hqK
      rw [show φ q = 0 from (hφO q ⟨hM.2.2.1 q hq, hqK⟩).self_of_nhds, zero_mul]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hZero]
    refine setIntegral_congr_fun (hK.image C.smooth_point.continuous).measurableSet ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [show φ (C.point x) = ψ x from (hφY x hx).self_of_nhds,
      show W (C.point x) = fderiv ℝ C.point x v from (hframe x hx).self_of_nhds,
      C.coord_point x]

end YauGap.Limit
