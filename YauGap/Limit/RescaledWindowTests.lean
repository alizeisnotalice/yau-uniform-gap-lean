module

public import YauGap.Limit.RescaledChartIntegrability
public import YauGap.Limit.RescaledCompactArea

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

variable {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}

/-- The weak first derivative on the actual compact chart window, in the form
required by the Euclidean blow-up test. -/
theorem SphereChartWindow.weak_first (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M) (v : E (n + 1))
    {K : Set (E (n + 1))} (hK : IsCompact K) {ψ : E (n + 1) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψK : tsupport ψ ⊆ K) :
    (∫ x in K, C.pullbackValue M c f x * fderiv ℝ ψ x v) =
      -(∫ x in K, C.pullbackDirectional M c f v x * ψ x) := by
  have hψd : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hW := IntegrableOn.mul_continuous_chart hK (C.integrableOn_pullbackValue hM hc hK hf) hψd
  have hP := IntegrableOn.mul_continuous_chart hK (C.integrableOn_pullbackDirectional hM hc hK hf v)
    hψ.continuous
  exact weak_first_of_integral_directional_test (volume.restrict K) v hW hP
    (C.firstDirectional_euclidean hM hc hf htrace v hK hψ hψK)

/-- The weak covariant test for the normalized area on a compact chart window. Both
the physical Poisson test and the restriction to the compact area subtype are exact. -/
theorem SphereChartWindow.weak_covariant (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {G : Lp ℝ 2 (surfaceMeasure M)} {u : sphereMeanZeroSpace n} (hu : IsSpherePoissonJet G u)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M)
    (hgradient : glueSphereRegions M c (roundGradient ∘ f)
      =ᵐ[sphereVolume n] (sideGradientL2 (unitSphere n) u.val : E (n + 2) → E (n + 2)))
    {r κ σ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hσ : 0 < σ) (hn : 1 ≤ n)
    {J : E (n + 1) → ℝ} (hJ : ContDiff ℝ ∞ J)
    (hJac : Area.jacobian C.point = fun x => r ^ (n + 1) * J x)
    {A : E (n + 1) → E (n + 1) →L[ℝ] E (n + 2)}
    (hA : Measurable A)
    (v : E (n + 1)) {K : Set (E (n + 1))} (hK : IsCompact K)
    (hDer : ∀ x ∈ K, fderiv ℝ C.point x = r • A x)
    {ν : E (n + 2) → E (n + 2)} (hν : Measurable ν) (hνM : EqOn ν (outwardSphereNormal M c) M)
    (e : sphere (0 : E (n + 1)) 1)
    {V : E (n + 1) → ℝ} (hV : Measurable V)
    (hCharge : ∀ᵐ q ∂surfaceMeasure M, q ∈ C.point '' K → G q = (κ / σ) * V (C.coord q))
    (hfin : rescaledSphereArea (surfaceMeasure M) C.point C.coord K
      (ENNReal.ofReal (κ / (σ * r ^ (n - 1)))) K ≠ ⊤)
    {ψ : E (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : tsupport ψ ⊆ K) :
    -(∫ x in K, C.pullbackDirectional M c f v x *
      (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v)) -
      (∫ x in K, C.directionalConnectionTerm M c f v x * ψ x * J x) =
      (∫ x in K, C.regularHessianDirectional M c f v x * ψ x * J x) -
        (∫ x : K, (V x.val * ⟪v, filledChartConormal M C.point A ν e x.val⟫_ℝ ^ 2) * ψ x.val
          ∂(compactAreaMeasure _ hfin : Measure K)) := by
  let μ := rescaledSphereArea (surfaceMeasure M) C.point C.coord K
    (ENNReal.ofReal (κ / (σ * r ^ (n - 1))))
  let F := fun x => (V x * ⟪v, filledChartConormal M C.point A ν e x⟫_ℝ ^ 2) * ψ x
  have hAv : Measurable (fun x => A x v) :=
    ((ContinuousLinearMap.apply ℝ (E (n + 2)) v).continuous.measurable).comp hA
  have h := C.rescaled_covariant_hessian_test hM hc hu hf htrace hgradient hr hκ hσ hn
    (hJ.differentiable (by simp)) hJac v hAv hK hDer hν hνM hV hCharge hψ hψK
  have hF : Measurable F := by
    have hm := measurable_filledChartConormal hM.1.measurableSet C.smooth_point.continuous.measurable hA hν e
    exact (hV.mul ((measurable_const.inner hm).pow_const (2 : ℕ))).mul hψ.continuous.measurable
  have hμ := integral_compact_rescaledSphereArea C.measurable_coord hK.measurableSet
    (hK.image C.smooth_point.continuous).measurableSet C.coord_point hfin hF
  have hEq : (∫ x, ψ x * (V x * ⟪v, ContinuousLinearMap.adjoint (A x) (ν (C.point x))⟫_ℝ ^ 2) ∂μ) =
      ∫ x, F x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_rescaledSphereArea_mem_interface hM.1.measurableSet
      C.smooth_point.continuous.measurable C.measurable_coord
      (hK.image C.smooth_point.continuous).measurableSet C.coord_point]
        with x hx
    classical
    have hφ : filledChartConormal M C.point A ν e x =
        ContinuousLinearMap.adjoint (A x) (ν (C.point x)) :=
      piecewise_eq_of_mem _ _ _ hx
    simp only [F, hφ]
    ring
  have hR := IntegrableOn.mul_continuous_chart hK
    (C.integrableOn_regularHessianDirectional hM hc hK hf v) (hψ.continuous.mul hJ.continuous)
  have hΓ := IntegrableOn.mul_continuous_chart hK
    (C.integrableOn_directionalConnectionTerm hM hc hK hf v) (hψ.continuous.mul hJ.continuous)
  have hφd : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hJd : Continuous (fun x => fderiv ℝ J x v) :=
    (hJ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hP := IntegrableOn.mul_continuous_chart hK
    (C.integrableOn_pullbackDirectional hM hc hK hf v)
    ((hφd.mul hJ.continuous).add (hψ.continuous.mul hJd))
  have hS : (∫ x in K, (C.regularHessianDirectional M c f v x + C.directionalConnectionTerm M c f v x) *
      ψ x * J x + C.pullbackDirectional M c f v x *
        (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v)) =
        ∫ x : K, (V x.val * ⟪v, filledChartConormal M C.point A ν e x.val⟫_ℝ ^ 2) * ψ x.val
          ∂(compactAreaMeasure _ hfin : Measure K) :=
    h.trans (hEq.trans hμ.symm)
  exact weak_covariant_of_integral_directional_test (F := E (n + 1)) (Z := K)
    (volume.restrict K) _ Subtype.val v
    (by simpa only [mul_assoc, Pi.mul_apply] using hR)
    (by simpa only [mul_assoc, Pi.mul_apply] using hΓ) hP hS

end YauGap.Limit
