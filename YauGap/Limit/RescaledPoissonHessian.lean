module

public import YauGap.Limit.RescaledPoissonChart
public import YauGap.Limit.RescaledJumpPullback

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Limit

open Geometry Harmonic Separation

variable {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}

def SphereChartWindow.regularHessianDirectional (C : SphereChartWindow n) (M : Set (E (n + 2)))
    (c : Round n → Bool) (f : Bool → E (n + 2) → ℝ) (v x : E (n + 1)) : ℝ :=
  glueSphereRegions M c (fun s q => roundHessian (f s) q (fderiv ℝ C.point x v) (fderiv ℝ C.point x v))
    (C.point x)

def SphereChartWindow.directionalConnectionTerm (C : SphereChartWindow n) (M : Set (E (n + 2)))
    (c : Round n → Bool) (f : Bool → E (n + 2) → ℝ) (v x : E (n + 1)) : ℝ :=
  glueSphereRegions M c (fun s _ =>
    fderiv ℝ (f s ∘ C.point) x (WithLp.toLp 2 (chartConnectionCoord C.point x v))) (C.point x)

/-- The ordinary directional second derivative in a spherical chart consists of
the covariant directional Hessian and the Christoffel contraction. -/
theorem SphereChartWindow.pullbackSecondDirectional_eq (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (v x : E (n + 1)) :
    C.pullbackSecondDirectional M c f v x =
      C.regularHessianDirectional M c f v x + C.directionalConnectionTerm M c f v x := by
  have he (s : Bool) (hs : C.point x ∈ closure (region M c s)) :
      localSecond (f s ∘ C.point) x v v =
        roundHessian (f s) (C.point x) (fderiv ℝ C.point x v) (fderiv ℝ C.point x v) +
        fderiv ℝ (f s ∘ C.point) x (WithLp.toLp 2 (chartConnectionCoord C.point x v)) :=
    (sub_eq_iff_eq_add).mp
      (localSecond_comp_sub_chartConnection_eq_roundHessian
        ((C.smooth_point.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
        ((hf s _ hs).of_le (by simp)) (Eventually.of_forall C.sphere_point)
        (C.regular.2.2.1 x (mem_univ _)))
  classical
  by_cases hs : C.point x ∈ region M c false
  · simpa [SphereChartWindow.pullbackSecondDirectional, SphereChartWindow.regularHessianDirectional,
      SphereChartWindow.directionalConnectionTerm, glueSphereRegions, hs] using
      he false (subset_closure hs)
  · have hs' : C.point x ∈ closure (region M c true) := by
      by_cases hface : C.point x ∈ M
      · rw [hc.region_closure hM true]
        exact Or.inr hface
      · have hb : C.point x ∈ region M c false ∪ region M c true := by
          rw [region_union]
          exact ⟨by simpa [Round, unitSphere, Metric.mem_sphere] using C.sphere_point x, hface⟩
        exact subset_closure (hb.resolve_left hs)
    simpa [SphereChartWindow.pullbackSecondDirectional, SphereChartWindow.regularHessianDirectional,
      SphereChartWindow.directionalConnectionTerm, glueSphereRegions, hs] using he true hs'

/-- The exact covariant Hessian test on scaled coordinates, with the original charge
transported using the prescribed normalized area and the real chart conormal. -/
theorem SphereChartWindow.rescaled_covariant_hessian_test (C : SphereChartWindow n)
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {G : Lp ℝ 2 (surfaceMeasure M)} {u : sphereMeanZeroSpace n} (hu : IsSpherePoissonJet G u)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M)
    (hgradient : glueSphereRegions M c (roundGradient ∘ f)
      =ᵐ[sphereVolume n] (sideGradientL2 (unitSphere n) u.val : E (n + 2) → E (n + 2)))
    {r κ σ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hσ : 0 < σ) (hn : 1 ≤ n)
    {J : E (n + 1) → ℝ} (hJ : Differentiable ℝ J)
    (hJac : Area.jacobian C.point = fun x => r ^ (n + 1) * J x)
    {A : E (n + 1) → E (n + 1) →L[ℝ] E (n + 2)}
    (v : E (n + 1)) (hAv : Measurable (fun x => A x v))
    {K : Set (E (n + 1))} (hK : IsCompact K)
    (hDer : ∀ x ∈ K, fderiv ℝ C.point x = r • A x)
    {ν : E (n + 2) → E (n + 2)} (hν : Measurable ν) (hνM : EqOn ν (outwardSphereNormal M c) M)
    {V : E (n + 1) → ℝ} (hV : Measurable V)
    (hCharge : ∀ᵐ q ∂surfaceMeasure M, q ∈ C.point '' K → G q = (κ / σ) * V (C.coord q))
    {ψ : E (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : tsupport ψ ⊆ K) :
    (∫ x in K, (C.regularHessianDirectional M c f v x + C.directionalConnectionTerm M c f v x) * ψ x * J x +
      C.pullbackDirectional M c f v x * (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v)) =
      ∫ x, ψ x * (V x * ⟪v, ContinuousLinearMap.adjoint (A x) (ν (C.point x))⟫_ℝ ^ 2)
        ∂rescaledSphereArea (surfaceMeasure M) C.point C.coord K (ENNReal.ofReal (κ / (σ * r ^ (n - 1)))) := by
  have h := C.secondDirectional_weighted hM hc hu hf htrace hgradient v hK hψ hψK
  have hDJ (x : E (n + 1)) : fderiv ℝ (fun y => r ^ (n + 1) * J y) x =
      r ^ (n + 1) • fderiv ℝ J x := fderiv_const_mul (hJ x) (r ^ (n + 1))
  simp only [SphereChartWindow.pullbackSecondDirectional_eq C hM hc hf v, hJac,
    hDJ, smul_apply, smul_eq_mul] at h
  have hEq :
      (∫ q in C.point '' K, ψ (C.coord q) *
        (G q * ⟪fderiv ℝ C.point (C.coord q) v, outwardSphereNormal M c q⟫_ℝ ^ 2) ∂surfaceMeasure M) =
      ∫ q in C.point '' K, ψ (C.coord q) *
        (((κ / σ) * V (C.coord q)) * ⟪fderiv ℝ C.point (C.coord q) v, ν q⟫_ℝ ^ 2) ∂surfaceMeasure M := by
    have hKS := (hK.image C.smooth_point.continuous).measurableSet
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := surfaceMeasure M) hKS,
      ae_restrict_of_ae hCharge, ae_restrict_of_ae
        (ae_restrict_mem (μ := (μHE[n] : Measure (E (n + 2)))) hM.1.measurableSet)]
      with q hqK hq hqM
    rw [hνM hqM, hq hqK]
  rw [hEq, integral_rescaled_directionalJump C.smooth_point.continuous.measurable C.measurable_coord
    C.coord_point (hK.image C.smooth_point.continuous).measurableSet hr hκ hσ hn hDer hν hV
    hψ.continuous.measurable v hAv] at h
  apply mul_left_cancel₀ (pow_ne_zero _ hr.ne')
  rw [← integral_const_mul, ← h]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

section SplitTests

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {Z : Type*} [MeasurableSpace Z]

/-- Separate the two Bochner terms of the first directional test. -/
theorem weak_first_of_integral_directional_test (dx : Measure F) {w p ψ : F → ℝ} (v : F)
    (hW : Integrable (fun x => w x * fderiv ℝ ψ x v) dx)
    (hP : Integrable (fun x => p x * ψ x) dx)
    (h : (∫ x, p x * ψ x + w x * fderiv ℝ ψ x v ∂dx) = 0) :
    (∫ x, w x * fderiv ℝ ψ x v ∂dx) = -(∫ x, p x * ψ x ∂dx) := by
  rw [integral_add hP hW] at h
  linarith

/-- The integrated directional Hessian balance in the order used by the local
contradiction. The interface measure carries the negative jump after integration
by parts. -/
theorem weak_covariant_of_integral_directional_test (dx : Measure F) (m : Measure Z)
    (q : Z → F) {p R Γ J ψ : F → ℝ} {S : Z → ℝ} (v : F)
    (hR : Integrable (fun x => R x * ψ x * J x) dx)
    (hΓ : Integrable (fun x => Γ x * ψ x * J x) dx)
    (hP : Integrable (fun x => p x *
      (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v)) dx)
    (h : (∫ x, (R x + Γ x) * ψ x * J x +
      p x * (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v) ∂dx) =
      (∫ z, S z * ψ (q z) ∂m)) :
    -(∫ x, p x * (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v) ∂dx) -
      (∫ x, Γ x * ψ x * J x ∂dx) =
      (∫ x, R x * ψ x * J x ∂dx) - (∫ z, S z * ψ (q z) ∂m) := by
  simp only [add_mul] at h
  have hAdd : Integrable (fun x => R x * ψ x * J x + Γ x * ψ x * J x) dx := hR.add hΓ
  rw [integral_add hAdd hP, integral_add hR hΓ] at h
  linarith

end SplitTests

end YauGap.Limit
