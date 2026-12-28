module

public import YauGap.Spectral.NormalChainStressBoundary
public import YauGap.Limit.PoissonRegions

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace MeasureTheory Topology

namespace YauGap.Spectral

open YauGap.Geometry YauGap.Harmonic YauGap.Limit

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- The contraction of the stress with the derivative of a smooth
tangent field along the sphere. -/
noncomputable def normalChainStressContraction (f : LocalAmbient n → ℝ)
    (Y : LocalAmbient n → LocalAmbient n) (x : LocalAmbient n) : ℝ :=
  let g := sphereProjectedGradient f x
  ‖g‖^2 * sphereDivergence Y x - ⟪g, fderiv ℝ Y x g⟫_ℝ

theorem normal_chain_sphere_stress_smooth {f : LocalAmbient n → ℝ}
    {Y : LocalAmbient n → LocalAmbient n} {x : LocalAmbient n}
    (hf : ContDiffAt ℝ ∞ f x) (hY : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (normalChainSphereStressAction f Y) x := by
  let g := sphereProjectedGradient f
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_sphereProjectedGradient_of_contDiffAt hf
  have h : ContDiffAt ℝ ∞ (fun y => ⟪g y, g y⟫_ℝ • Y y - ⟪g y, Y y⟫_ℝ • g y) x :=
    ((hg.inner ℝ hg).smul hY).sub ((hg.inner ℝ hY).smul hg)
  convert h using 1
  ext y
  simp only [normalChainSphereStressAction, normal_chain_stress_apply, g, real_inner_self_eq_norm_sq]

/-- The stress divergence identity holds on the actual sphere and
actual hypersurface area, with the true regular Hessian and the
interface charge as its two sources. -/
theorem normal_chain_sphere_stress_weak (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a b : LocalAmbient n → ℝ}
    (hf : ∀ s x, x ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) x)
    (hE : ∀ s x, x ∈ closure (Separation.region M c s) →
      ∀ᶠ y in 𝓝 x, fderiv ℝ (f s) y y = 0)
    (hH : ∀ s x, x ∈ Separation.region M c s → Laplacian.laplacian (f s) x = 0)
    (ha : Differentiable ℝ a) (hTrace : ∀ s, EqOn (f s) a M)
    (hb : EqOn b (sphereTraceCharge M c f) M)
    (Y : LocalAmbient n → LocalAmbient n) (hY : ContDiff ℝ ∞ Y)
    (hYt : ∀ x, ‖x‖ = 1 → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, glueSphereRegions M c (fun s y =>
      roundHessian (f s) y (sphereProjectedGradient (f s) y) (Y y) +
        normalChainStressContraction (f s) Y y) x ∂sphereVolume n) =
      -(∫ y, b y * ⟪surfaceGradient M a y, Y y⟫_ℝ ∂surfaceMeasure M) := by
  let B (s : Bool) := normalChainSphereStressAction (f s) Y
  have hBs (s : Bool) (x : LocalAmbient n) (hx : x ∈ closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (B s) x := normal_chain_sphere_stress_smooth (hf s x hx) hY.contDiffAt
  have hBt (s : Bool) (x : LocalAmbient n) (hx : ‖x‖ = 1) : ⟪x, B s x⟫_ℝ = 0 := by
    change ⟪x, normalChainStress (sphereProjectedGradient (f s) x) (Y x)⟫_ℝ = 0
    rw [normal_chain_stress_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (Y x) x, hYt x hx, inner_sphereProjectedGradient_position hx,
      mul_zero, mul_zero, sub_zero]
  have hBdy (s : Bool) (x : LocalAmbient n) (hx : x ∈ M) :
      DifferentiableAt ℝ (f s) x := by
    have hClosure : x ∈ closure (Separation.region M c s) := by
      rw [hc.region_closure hM s]
      exact Or.inr hx
    exact (hf s x hClosure).differentiableAt (by simp)
  have hJump := normal_chain_sphere_stress_boundary hM hc hBdy ha hTrace hb Y
  have hStokes := integral_sphereRegions_stokes hM hc hBs hBt
    (g := fun _ => 1) contDiff_const
  simp [sphereDivergenceTest, fderiv_const_apply] at hStokes
  let D (s : Bool) (x : LocalAmbient n) :=
    roundHessian (f s) x (sphereProjectedGradient (f s) x) (Y x) +
      normalChainStressContraction (f s) Y x
  have hDiv (s : Bool) (x : LocalAmbient n) (hx : x ∈ Separation.region M c s) :
      sphereDivergence (B s) x = D s x := by
    have hnorm : ‖x‖ = 1 := by
      simpa only [Separation.Round, mem_sphere, dist_zero_right] using (Separation.region_subset M c s hx).1
    have h := normal_chain_sphere_stress_divergence hnorm (hf s x (subset_closure hx))
      (hE s x (subset_closure hx)) (hH s x hx) (hY.differentiable (by simp) x) (hYt x hnorm)
    exact h.trans (by dsimp only [D, normalChainStressContraction]; ring)
  have hVol : EqOn (glueSphereRegions M c (sphereDivergence ∘ B)) (glueSphereRegions M c D)
      (sphere 0 1 \ M) := by
    intro y hy
    have hside : y ∈ Separation.region M c false ∪ Separation.region M c true :=
      by rwa [Separation.region_union]
    have hEq (s : Bool) (hs : y ∈ Separation.region M c s) :
        glueSphereRegions M c (sphereDivergence ∘ B) y = glueSphereRegions M c D y := by
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ B) s hs, eqOn_glueSphereRegions D s hs]
      exact hDiv s y hs
    exact hside.elim (hEq false) (hEq true)
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hVol,
    setIntegral_congr_fun hM.1.measurableSet hJump] at hStokes
  simp only [neg_mul, integral_neg] at hStokes
  change (∫ y, glueSphereRegions M c D y
    ∂(μHE[n+1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M)) =
    -∫ y, b y * ⟪surfaceGradient M a y, Y y⟫_ℝ ∂surfaceMeasure M at hStokes
  rw [sphereVolume_eq_twoSided hM] at hStokes
  exact hStokes

end YauGap.Spectral
