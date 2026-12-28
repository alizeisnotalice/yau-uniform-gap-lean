module

public import YauGap.Limit.PoissonJet
public import YauGap.RayleighHilbert
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Limit

open Harmonic

variable {n : ℕ} {M : Set (E (n + 2))}

def centeredSurfaceRestriction (hM : Hypersurface M) :
    CenteredSphereTests n →ₗ[ℝ] Lp ℝ 2 (surfaceMeasure M) where
  toFun f := surfaceL2 hM f.val.val (SmoothSphereTests.smooth f.val).continuous
  map_add' f g := surfaceL2_add hM (SmoothSphereTests.smooth f.val).continuous (SmoothSphereTests.smooth g.val).continuous
  map_smul' c f := surfaceL2_mul hM (SmoothSphereTests.smooth f.val).continuous c

section DenseTrace

variable {A H V : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def extendDenseTrace (J : A →ₗ[ℝ] H) (T : A →ₗ[ℝ] V) :
    {L : H →L[ℝ] V // DenseRange J →
      (∃ C : ℝ, ∀ a, ‖T a‖ ≤ C * ‖J a‖) → ∀ a, L (J a) = T a} :=
  ⟨LinearMap.extendOfNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
      (E := A) (Eₗ := H) (F := V) T J,
    fun hJ hT a => LinearMap.extendOfNorm_eq (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
      (E := A) (Eₗ := H) (F := V) (f := T) (e := J) hJ hT a⟩

end DenseTrace

theorem centeredSurfaceRestriction_bound (hM : Hypersurface M)
    (htrace : ∃ C : ℝ, ∀ f : E (n + 2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      surfaceMass M f ≤ C * ‖sideJetL2 (unitSphere n) f hf‖ ^ 2) :
    ∃ C, ∀ g : CenteredSphereTests n,
      ‖centeredSurfaceRestriction hM g‖ ≤ C * ‖centeredSphereJetIn n g‖ := by
  obtain ⟨C, hC⟩ := htrace
  refine ⟨√(max C 0), fun g => ?_⟩
  change ‖surfaceL2 hM g.val.val (SmoothSphereTests.smooth g.val).continuous‖ ≤
    √(max C 0) * ‖sideJetL2 (unitSphere n) g.val.val (SmoothSphereTests.smooth g.val)‖
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [surfaceL2_norm_sq, mul_pow, Real.sq_sqrt (le_max_right C 0)]
  exact (hC g.val.val (SmoothSphereTests.smooth g.val)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- The continuous trace map with its compatibility on actual smooth spherical jets. -/
def sphereJetTraceWithSpec (hM : Hypersurface M) :
    {L : sphereMeanZeroSpace n →L[ℝ] Lp ℝ 2 (surfaceMeasure M) //
      (∃ C : ℝ, ∀ f : E (n + 2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
        surfaceMass M f ≤ C * ‖sideJetL2 (unitSphere n) f hf‖ ^ 2) →
      ∀ f : CenteredSphereTests n, L (centeredSphereJetIn n f) = centeredSurfaceRestriction hM f} := by
  let T := extendDenseTrace (A := CenteredSphereTests n) (H := sphereMeanZeroSpace n)
    (V := Lp ℝ 2 (surfaceMeasure M)) (centeredSphereJetIn n) (centeredSurfaceRestriction hM)
  refine ⟨T.val, ?_⟩
  intro htrace f
  refine T.property (denseRange_centeredSphereJetIn n) ?_ f
  exact centeredSurfaceRestriction_bound (n := n) hM htrace

abbrev sphereJetTrace (hM : Hypersurface M) :
    sphereMeanZeroSpace n →L[ℝ] Lp ℝ 2 (surfaceMeasure M) :=
  (sphereJetTraceWithSpec hM).val

theorem sphereJetTrace_centered (hM : Hypersurface M)
    (htrace : ∃ C : ℝ, ∀ f : E (n + 2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      surfaceMass M f ≤ C * ‖sideJetL2 (unitSphere n) f hf‖ ^ 2)
    (f : CenteredSphereTests n) :
    sphereJetTrace hM (centeredSphereJetIn n f) = centeredSurfaceRestriction hM f :=
  (sphereJetTraceWithSpec hM).property htrace f

/-- The scalar compensation making a surface load have zero total mass. -/
def spherePoissonCompensation (G : Lp ℝ 2 (surfaceMeasure M)) : ℝ :=
  (∫ x, G x ∂surfaceMeasure M) / (sphereVolume n).real univ

/-- The potential for a surface charge, normalized by zero spherical mean. -/
def spherePoissonJet (hM : Hypersurface M) :
    Lp ℝ 2 (surfaceMeasure M) →L[ℝ] sphereMeanZeroSpace n :=
  (variationForm (sideGradientL2 (unitSphere n)) (sphereMeanZeroSpace n)).inverse.comp
    ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (sphereJetTrace hM) ∘L innerSL ℝ)

theorem spherePoissonJet_pairing (hM : Hypersurface M) (G : Lp ℝ 2 (surfaceMeasure M))
    (q : sphereMeanZeroSpace n) :
    ⟪sideGradientL2 (unitSphere n) (spherePoissonJet hM G).val,
      sideGradientL2 (unitSphere n) q.val⟫_ℝ = ⟪G, sphereJetTrace hM q⟫_ℝ := by
  let A := variationForm (sideGradientL2 (unitSphere n)) (sphereMeanZeroSpace n)
  let L := (innerSL ℝ G).comp (sphereJetTrace hM)
  have heq : L = A (spherePoissonJet hM G) :=
    (Regularity.invertible_of_coercive (sphereMeanZero_coercive n)).inverse_apply_eq.mp rfl
  exact (DFunLike.congr_fun heq q).symm

/-- The distributional Poisson equation for any ambient smooth test. The total surface
load fixes the constant volume term. -/
def IsSpherePoissonJet (G : Lp ℝ 2 (surfaceMeasure M)) (p : sphereMeanZeroSpace n) : Prop :=
  ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
    (∫ x, ⟪sideGradientL2 (unitSphere n) p.val x, Geometry.roundGradient f x⟫_ℝ
      ∂sphereVolume n) =
      (∫ x, G x * f x ∂surfaceMeasure M) -
        spherePoissonCompensation G * (∫ x, f x ∂sphereVolume n)

theorem spherePoissonJet_weak (hM : Hypersurface M)
    (htrace : ∃ C : ℝ, ∀ f : E (n + 2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      surfaceMass M f ≤ C * ‖sideJetL2 (unitSphere n) f hf‖ ^ 2)
    (G : Lp ℝ 2 (surfaceMeasure M)) : IsSpherePoissonJet G (spherePoissonJet hM G) := by
  intro f hf
  let a := (∫ x, f x ∂sphereVolume n) / (sphereVolume n).real univ
  let f₀ := centerSphereTest f hf
  have hp := spherePoissonJet_pairing hM G (centeredSphereJetIn n f₀)
  rw [sphereJetTrace_centered hM htrace, L2.inner_def, L2.inner_def] at hp
  let I := sideGradientL2 (unitSphere n) (spherePoissonJet hM G).val
  have hLeft :
      (∫ x, ⟪I x, sideGradientL2 (unitSphere n) (centeredSphereJetIn n f₀).val x⟫_ℝ
        ∂sideMeasure (unitSphere n)) =
      ∫ x, ⟪I x, Geometry.roundGradient f x⟫_ℝ ∂sphereVolume n := by
    rw [← sideMeasure_unitSphere]
    apply integral_congr_ae
    have h := sideGradientL2_sideJetL2_ae (D := unitSphere n)
      (fun x => f x - a) (hf.sub contDiff_const)
    filter_upwards [h] with x hx
    change ⟪I x, sideGradientL2 (unitSphere n)
      (sideJetL2 (unitSphere n) (fun x => f x - a) (hf.sub contDiff_const)) x⟫_ℝ = _
    rw [hx, roundGradient_sub_const (hf.differentiable (by simp))]
  have hRight :
      (∫ x, ⟪G x, centeredSurfaceRestriction hM f₀ x⟫_ℝ ∂surfaceMeasure M) =
      ∫ x, G x * (f x - a) ∂surfaceMeasure M := by
    apply integral_congr_ae
    filter_upwards [surfaceL2_ae hM (fun x => f x - a) (hf.sub contDiff_const).continuous] with x hx
    change ⟪G x, surfaceL2 hM (fun x => f x - a) (hf.sub contDiff_const).continuous x⟫_ℝ = _
    rw [hx, Real.inner_apply, mul_comm]
  have hi : Integrable (fun x => G x * f x) (surfaceMeasure M) := by
    apply (L2.integrable_inner (𝕜 := ℝ) G (surfaceL2 hM f hf.continuous)).congr
    filter_upwards [surfaceL2_ae hM f hf.continuous] with x hx
    rw [hx, Real.inner_apply, mul_comm]
  have hG : Integrable G (surfaceMeasure M) := by
    let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
    apply (L2.integrable_inner (𝕜 := ℝ) G (Lp.const _ _ 1)).congr
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := surfaceMeasure M) (c := (1 : ℝ))]
      with x hx
    change (Lp.const 2 (surfaceMeasure M) (1 : ℝ) : E (n + 2) → ℝ) x = 1 at hx
    rw [hx, Real.inner_apply, mul_one]
  rw [← hLeft, hp, hRight]
  simp_rw [mul_sub]
  rw [integral_sub hi (hG.mul_const a), integral_mul_const]
  unfold spherePoissonCompensation
  congr 1
  dsimp [a]
  ring

theorem spherePoissonJet_unique (hM : Hypersurface M)
    (htrace : ∃ C : ℝ, ∀ f : E (n + 2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      surfaceMass M f ≤ C * ‖sideJetL2 (unitSphere n) f hf‖ ^ 2)
    {G : Lp ℝ 2 (surfaceMeasure M)} {p : sphereMeanZeroSpace n}
    (hp : IsSpherePoissonJet G p) : p = spherePoissonJet hM G := by
  let A := variationForm (sideGradientL2 (unitSphere n)) (sphereMeanZeroSpace n)
  let u := spherePoissonJet hM G
  have heq : A p = A u := by
    ext q
    refine (denseRange_centeredSphereJetIn n).induction_on q
      (isClosed_eq (A p).continuous (A u).continuous) ?_
    intro f
    have he := (hp f.val.val (SmoothSphereTests.smooth f.val)).trans ((spherePoissonJet_weak hM htrace G)
      f.val.val (SmoothSphereTests.smooth f.val)).symm
    have hcalc (w : sphereMeanZeroSpace n) :
        A w (centeredSphereJetIn n f) =
          ∫ x, ⟪sideGradientL2 (unitSphere n) w.val x, Geometry.roundGradient f.val.val x⟫_ℝ
            ∂sphereVolume n := by
      dsimp only [A]
      rw [variationForm_apply, L2.inner_def, ← sideMeasure_unitSphere]
      apply integral_congr_ae
      filter_upwards [sideGradientL2_sideJetL2_ae (D := unitSphere n) f.val.val (SmoothSphereTests.smooth f.val)]
        with x hx
      exact congrArg (inner ℝ (sideGradientL2 (unitSphere n) w.val x)) hx
    exact (hcalc p).trans (he.trans (hcalc u).symm)
  have hInv := Regularity.invertible_of_coercive (sphereMeanZero_coercive n)
  exact hInv.injective heq

end YauGap.Limit
