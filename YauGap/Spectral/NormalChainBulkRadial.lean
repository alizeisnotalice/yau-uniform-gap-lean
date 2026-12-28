module

public import YauGap.Spectral.NormalChainStressRadial
public import YauGap.Spectral.NormalChainSphereMeasure

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Generic integrability of continuous fields on both actual chamber
closures, with the actual full sphere volume. -/
theorem normal_chain_integrable_glued {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {u : Bool → LocalAmbient n → F}
    (h : ∀ s, ContinuousOn (u s) (closure (Separation.region M c s))) :
    Integrable (glueSphereRegions M c u) (sphereVolume n) := by
  rw [← sphereVolume_eq_twoSided hM]
  exact integrableOn_glueSphereRegions hM hc h

theorem normal_chain_ae_chamber (hM : Hypersurface M) :
    ∀ᵐ y ∂sphereVolume n, y ∈ Separation.region M c false ∪ Separation.region M c true := by
  rw [Separation.region_union,← sphereVolume_eq_twoSided hM]
  exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)

theorem normal_chain_glued_integral_add (hM : Hypersurface M)
    (U V : Bool → LocalAmbient n → ℝ) :
    glueSphereRegions M c (fun s y=>U s y+V s y) =
      fun y=>glueSphereRegions M c U y+glueSphereRegions M c V y := by
  funext y
  by_cases hy : y∈Separation.region M c false <;> simp [glueSphereRegions,hy]

/-- Radial test of the genuine bulk stress, in its signed form. This
retains the exact signed boundary source for the weak limit. -/
theorem normal_chain_bulk_radial_signed (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a d : LocalAmbient n → ℝ}
    (hf : ∀ s y, y ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) y)
    (hE : ∀ s y, y ∈ closure (Separation.region M c s) →
      ∀ᶠ z in 𝓝 y, fderiv ℝ (f s) z z = 0)
    (hH : ∀ s y, y ∈ Separation.region M c s → Laplacian.laplacian (f s) y = 0)
    (ha : Differentiable ℝ a) (hTrace : ∀ s, EqOn (f s) a M)
    (hd : EqOn d (sphereTraceCharge M c f) M)
    (x : LocalAmbient n) (hx : ‖x‖=1) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 (Real.pi/2)) (hB : ∀ t,0≤b t) :
    let r y := normalChainAngularRadius x y
    let Y := besselTraceSphereCutoff x b
    let g := glueSphereRegions M c (sphereProjectedGradient ∘ f)
    (∫ y, ‖g y‖^2*((n:ℝ)*(Real.cos (r y)*normalChainRadialCutoff b (r y)) -
        Real.sin (r y)*b (r y)) ∂sphereVolume n) ≤
      -(∫ y,d y*⟪surfaceGradient M a y,Y y⟫_ℝ ∂surfaceMeasure M) -
        ∫ y,glueSphereRegions M c (fun s z=>roundHessian (f s) z
          (sphereProjectedGradient (f s) z) (Y z)) y ∂sphereVolume n := by
  let r y := normalChainAngularRadius x y
  let Y := besselTraceSphereCutoff x b
  let g := glueSphereRegions M c (sphereProjectedGradient ∘ f)
  let H s y := roundHessian (f s) y (sphereProjectedGradient (f s) y) (Y y)
  let T s y := normalChainStressContraction (f s) Y y
  have hY : ContDiff ℝ ∞ Y := bessel_trace_sphere_cutoff_smooth x hb hs
  have hT := normal_chain_sphere_stress_weak hM hc hf hE hH ha hTrace hd Y hY
    (fun y hy=>bessel_trace_sphere_cutoff_tangent x y hy b)
  have hHess : ∀ s y, y ∈ closure (Separation.region M c s) →
      ContinuousAt (H s) y := by
    intro s y hy
    have h := hf s y hy
    have hg := contDiffAt_sphereProjectedGradient_of_contDiffAt h
    unfold H roundHessian
    exact (((((h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt).clm_apply hg.continuousAt).clm_apply hY.continuous.continuousAt).sub
      (((h.continuousAt_fderiv (by simp)).clm_apply continuousAt_id).mul
        (hg.continuousAt.inner hY.continuous.continuousAt))
  have hContT : ∀ s y, y ∈ closure (Separation.region M c s) →
      ContinuousAt (T s) y := by
    intro s y hy
    have hg := contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s y hy)
    unfold T normalChainStressContraction
    exact ((hg.continuousAt.norm.pow 2).mul
      (continuousAt_sphereDivergence_of_contDiffAt (hY.contDiffAt.of_le (by simp)))).sub
      (hg.continuousAt.inner ((hY.contDiffAt.continuousAt_fderiv (by simp)).clm_apply hg.continuousAt))
  have hI₁ := normal_chain_integrable_glued hM hc (fun s y hy => (hHess s y hy).continuousWithinAt)
  have hI₂ := normal_chain_integrable_glued hM hc (fun s y hy => (hContT s y hy).continuousWithinAt)
  change (∫ y,glueSphereRegions M c (fun s y=>H s y+T s y) y ∂sphereVolume n) = _ at hT
  rw [normal_chain_glued_integral_add hM H T,integral_add hI₁ hI₂] at hT
  let Q y := (n:ℝ)*(Real.cos (r y)*normalChainRadialCutoff b (r y)) - Real.sin (r y)*b (r y)
  have hr : Continuous r := Real.continuous_arccos.comp (continuous_const.inner continuous_id)
  have hCut := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
  have hQ : Continuous Q := (((Real.continuous_cos.comp hr).mul (hCut.comp hr)).const_mul _).sub
    ((Real.continuous_sin.comp hr).mul (hb.continuous.comp hr))
  have hI₀ : Integrable (fun y=>‖g y‖^2*Q y) (sphereVolume n) := by
    have hI : Integrable (glueSphereRegions M c (fun s y=>‖sphereProjectedGradient (f s) y‖^2*Q y))
        (sphereVolume n) :=
      normal_chain_integrable_glued hM hc (fun s y hy =>
        (((contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s y hy)).continuousAt.norm.pow 2).mul
          hQ.continuousAt).continuousWithinAt)
    apply hI.congr
    exact ae_of_all _ fun y => by
      by_cases hy : y∈Separation.region M c false <;> simp [g,glueSphereRegions,hy]
  have hMono : (∫ y, ‖g y‖^2*Q y ∂sphereVolume n) ≤
      ∫ y,glueSphereRegions M c T y ∂sphereVolume n := by
    apply integral_mono_ae hI₀ hI₂
    filter_upwards [normal_chain_ae_chamber (c := c) hM] with y hy
    have ho (s : Bool) (hys : y∈Separation.region M c s) :
        ‖g y‖^2*Q y ≤ glueSphereRegions M c T y := by
      have hy₁ : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using (Separation.region_subset M c s hys).1
      change ‖glueSphereRegions M c (sphereProjectedGradient ∘ f) y‖^2*Q y ≤
        glueSphereRegions M c T y
      rw [eqOn_glueSphereRegions _ s hys,eqOn_glueSphereRegions _ s hys]
      exact normal_chain_stress_radial_lower x y hx hy₁ (f s) hb hs hB
    exact hy.elim (ho false) (ho true)
  change (∫ y,‖g y‖^2*Q y ∂sphereVolume n) ≤ _
  linarith only [hMono,hT]

end YauGap.Spectral
