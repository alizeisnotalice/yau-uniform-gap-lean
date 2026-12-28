module

public import YauGap.RayleighVariation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))}

/-- Integration on the compact surface needs only continuity of the restriction. -/
theorem integrable_surface_of_continuous (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : Continuous f) : Integrable f (surfaceMeasure M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h := hf.continuousOn.integrableOn_compact (μ := surfaceMeasure M) hM.1
  change Integrable f ((surfaceMeasure M).restrict M) at h
  simpa only [surfaceMeasure, Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)] using h

theorem memLp_surface (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : Continuous f) : MemLp f 2 (surfaceMeasure M) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (integrable_surface_of_continuous hM (hf.pow 2))

theorem memLp_surfaceGradient (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) : MemLp (surfaceGradient M f) 2 (surfaceMeasure M) := by
  have hc := continuousOn_surfaceGradient hM.2.2.2.1 hf
  have ha := (hc.aemeasurable (μ := surfaceMeasure M) hM.1.measurableSet).aestronglyMeasurable
  have ha' : AEStronglyMeasurable (surfaceGradient M f) (surfaceMeasure M) := by
    simpa only [surfaceMeasure, Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)] using ha
  exact (memLp_two_iff_integrable_sq_norm ha').mpr (integrable_surfaceGradient_sq hM hf)

/-- A continuous ambient representative viewed in the induced surface (L^2) space. -/
def surfaceL2 (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : Continuous f) :
    Lp ℝ 2 (surfaceMeasure M) :=
  (memLp_surface hM hf).toLp f

/-- The tangential gradient of a (C^1) representative viewed in vector-valued surface (L^2). -/
def surfaceGradientL2 (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ 1 f) :
    Lp (E (n + 2)) 2 (surfaceMeasure M) :=
  (memLp_surfaceGradient hM hf).toLp (surfaceGradient M f)

theorem surfaceL2_ae (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : Continuous f) :
    (surfaceL2 hM f hf : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] f :=
  MemLp.coeFn_toLp _

theorem surfaceGradientL2_ae (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ 1 f) :
    (surfaceGradientL2 hM f hf : E (n + 2) → E (n + 2)) =ᵐ[surfaceMeasure M] surfaceGradient M f :=
  MemLp.coeFn_toLp _

theorem surfaceL2_congr (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (heq : f =ᵐ[surfaceMeasure M] g) :
    surfaceL2 hM f hf = surfaceL2 hM g hg :=
  Lp.ext ((surfaceL2_ae hM f hf).trans (heq.trans (surfaceL2_ae hM g hg).symm))

theorem surfaceGradientL2_congr (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (heq : EqOn f g M) :
    surfaceGradientL2 hM f hf = surfaceGradientL2 hM g hg := by
  apply Lp.ext
  have hmem : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  have h := surfaceGradient_congr hM.2.2.2.1 hf.differentiable_one hg.differentiable_one heq
  have he : surfaceGradient M f =ᵐ[surfaceMeasure M] surfaceGradient M g :=
    hmem.mono fun _ hx => h hx
  exact (surfaceGradientL2_ae hM f hf).trans (he.trans (surfaceGradientL2_ae hM g hg).symm)

theorem surfaceL2_add (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    surfaceL2 hM (fun x => f x + g x) (hf.add hg) = surfaceL2 hM f hf + surfaceL2 hM g hg := by
  apply Lp.ext
  filter_upwards [surfaceL2_ae hM (fun x => f x + g x) (hf.add hg), surfaceL2_ae hM f hf, surfaceL2_ae hM g hg,
    Lp.coeFn_add (surfaceL2 hM f hf) (surfaceL2 hM g hg)] with x hfg hfx hgx hadd
  rw [hfg, hadd, Pi.add_apply, hfx, hgx]

theorem surfaceL2_sub (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    surfaceL2 hM (fun x => f x - g x) (hf.sub hg) = surfaceL2 hM f hf - surfaceL2 hM g hg := by
  apply Lp.ext
  filter_upwards [surfaceL2_ae hM (fun x => f x - g x) (hf.sub hg), surfaceL2_ae hM f hf, surfaceL2_ae hM g hg,
    Lp.coeFn_sub (surfaceL2 hM f hf) (surfaceL2 hM g hg)] with x hfg hfx hgx hsub
  rw [hfg, hsub, Pi.sub_apply, hfx, hgx]

theorem surfaceL2_mul (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : Continuous f) (t : ℝ) :
    surfaceL2 hM (fun x => t * f x) (continuous_const.mul hf) = t • surfaceL2 hM f hf := by
  apply Lp.ext
  filter_upwards [surfaceL2_ae hM (fun x => t * f x) (continuous_const.mul hf), surfaceL2_ae hM f hf,
    Lp.coeFn_smul t (surfaceL2 hM f hf)] with x htf hfx hsmul
  rw [htf, hsmul, Pi.smul_apply, hfx, smul_eq_mul]

private theorem surfaceGradient_add_aux {f g : E (n + 2) → ℝ} {x : E (n + 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    surfaceGradient M (fun y => f y + g y) x = surfaceGradient M f x + surfaceGradient M g x := by
  simpa only [one_mul, one_smul] using surfaceGradient_add_mul (M := M) hf hg 1

private theorem surfaceGradient_sub_aux {f g : E (n + 2) → ℝ} {x : E (n + 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    surfaceGradient M (fun y => f y - g y) x = surfaceGradient M f x - surfaceGradient M g x := by
  have hd : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  unfold surfaceGradient gradient
  rw [hd, map_sub, map_sub]

private theorem surfaceGradient_mul_aux {f : E (n + 2) → ℝ} {x : E (n + 2)}
    (hf : DifferentiableAt ℝ f x) (t : ℝ) :
    surfaceGradient M (fun y => t * f y) x = t • surfaceGradient M f x := by
  unfold surfaceGradient gradient
  rw [fderiv_const_mul hf t]
  simp

theorem surfaceGradientL2_add (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    surfaceGradientL2 hM (fun x => f x + g x) (hf.add hg) =
      surfaceGradientL2 hM f hf + surfaceGradientL2 hM g hg := by
  apply Lp.ext
  filter_upwards [surfaceGradientL2_ae hM _ (hf.add hg), surfaceGradientL2_ae hM f hf,
    surfaceGradientL2_ae hM g hg, Lp.coeFn_add (surfaceGradientL2 hM f hf)
      (surfaceGradientL2 hM g hg)] with x hfg hfx hgx hadd
  rw [hfg, hadd, Pi.add_apply, hfx, hgx, surfaceGradient_add_aux (hf.differentiable_one x)
    (hg.differentiable_one x)]

theorem surfaceGradientL2_sub (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    surfaceGradientL2 hM (fun x => f x - g x) (hf.sub hg) =
      surfaceGradientL2 hM f hf - surfaceGradientL2 hM g hg := by
  apply Lp.ext
  filter_upwards [surfaceGradientL2_ae hM _ (hf.sub hg), surfaceGradientL2_ae hM f hf,
    surfaceGradientL2_ae hM g hg, Lp.coeFn_sub (surfaceGradientL2 hM f hf)
      (surfaceGradientL2 hM g hg)] with x hfg hfx hgx hsub
  rw [hfg, hsub, Pi.sub_apply, hfx, hgx, surfaceGradient_sub_aux (hf.differentiable_one x)
    (hg.differentiable_one x)]

theorem surfaceGradientL2_mul (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) :
    surfaceGradientL2 hM (fun x => t * f x) (contDiff_const.mul hf) = t • surfaceGradientL2 hM f hf := by
  apply Lp.ext
  filter_upwards [surfaceGradientL2_ae hM _ (contDiff_const.mul hf), surfaceGradientL2_ae hM f hf,
    Lp.coeFn_smul t (surfaceGradientL2 hM f hf)] with x htf hfx hsmul
  rw [htf, hsmul, Pi.smul_apply, hfx, surfaceGradient_mul_aux (hf.differentiable_one x)]

theorem inner_surfaceL2 (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ⟪surfaceL2 hM f hf, surfaceL2 hM g hg⟫_ℝ = surfaceInner M f g := by
  rw [L2.inner_def, surfaceInner]
  apply integral_congr_ae
  filter_upwards [surfaceL2_ae hM f hf, surfaceL2_ae hM g hg] with x hx hy
  rw [hx, hy, RCLike.inner_apply']
  rfl

theorem inner_surfaceGradientL2 (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ⟪surfaceGradientL2 hM f hf, surfaceGradientL2 hM g hg⟫_ℝ = dirichletForm M f g := by
  rw [L2.inner_def, dirichletForm]
  apply integral_congr_ae
  filter_upwards [surfaceGradientL2_ae hM f hf, surfaceGradientL2_ae hM g hg] with x hx hy
  rw [hx, hy]

theorem surfaceL2_norm_sq (hM : Hypersurface M) {f : E (n + 2) → ℝ} (hf : Continuous f) :
    ‖surfaceL2 hM f hf‖ ^ 2 = surfaceMass M f := by
  rw [← real_inner_self_eq_norm_sq, inner_surfaceL2, surfaceInner_self]

theorem surfaceGradientL2_norm_sq (hM : Hypersurface M) {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    ‖surfaceGradientL2 hM f hf‖ ^ 2 = dirichletEnergy M f := by
  rw [← real_inner_self_eq_norm_sq, inner_surfaceGradientL2, dirichletForm_self]

theorem surfaceL2_norm_sub_sq (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖surfaceL2 hM f hf - surfaceL2 hM g hg‖ ^ 2 = surfaceMass M (fun x => f x - g x) := by
  rw [← surfaceL2_sub hM hf hg, surfaceL2_norm_sq]

theorem surfaceGradientL2_norm_sub_sq (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ‖surfaceGradientL2 hM f hf - surfaceGradientL2 hM g hg‖ ^ 2 =
      dirichletEnergy M (fun x => f x - g x) := by
  rw [← surfaceGradientL2_sub hM hf hg, surfaceGradientL2_norm_sq]

/-- The constant-one function in surface (L^2). -/
def surfaceOneL2 (hM : Hypersurface M) : Lp ℝ 2 (surfaceMeasure M) :=
  surfaceL2 hM (fun _ => 1) continuous_const

theorem inner_surfaceL2_one (hM : Hypersurface M) {f : E (n + 2) → ℝ} (hf : Continuous f) :
    ⟪surfaceL2 hM f hf, surfaceOneL2 hM⟫_ℝ = ∫ x, f x ∂surfaceMeasure M := by
  simp only [surfaceOneL2, inner_surfaceL2, surfaceInner, mul_one]

end YauGap
