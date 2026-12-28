module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Smooth parameter families on a compact set

The target space of continuous functions carries the supremum norm.
The estimate for the derivative is uniform over the compact set. -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Filter Function Set Metric
open scoped ContDiff Topology

variable {P X F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

def applyFamilyLinear {K : Type} [TopologicalSpace K] :
    C(K, P →L[ℝ] F) →ₗ[ℝ] P →ₗ[ℝ] C(K,F) :=
    { toFun := fun f =>
        { toFun := fun v => ⟨fun k => f k v, f.continuous.clm_apply continuous_const⟩
          map_add' := fun v w => ContinuousMap.ext fun k => map_add (f k) v w
          map_smul' := fun c v => ContinuousMap.ext fun k => map_smul (f k) c v }
      map_add' := fun _ _ => LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Apply each member of a continuous family of linear maps to the same vector. -/
def applyFamily {K : Type} [TopologicalSpace K] [CompactSpace K] :
    C(K, P →L[ℝ] F) →L[ℝ] P →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, P →L[ℝ] F)) (F := P) (G := C(K,F))
    applyFamilyLinear 1 (by
      intro f v
      rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
      intro k
      exact ((f k).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm k) (norm_nonneg _)))

/-- A parameter slice with values in the space of continuous functions on K. -/
def family (K : Set X) (f : P × X → F) (p : P) : C(K, F) :=
  ContinuousMap.mkD (K.domRestrict (fun x => f (p, x))) 0

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
theorem family_apply {K : Set X} {f : P × X → F} {p : P}
    (hf : ∀ x ∈ K, ContinuousAt f (p, x)) (x : K) : family K f p x = f (p, x) := by
  have h : ContinuousOn (fun y => f (p, y)) K := fun y hy =>
    ((hf y hy).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact ContinuousMap.mkD_apply_of_continuousOn h

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
theorem continuousOn_family {U : Set P} {K : Set X} {f : P × X → F}
    (hf : ∀ p ∈ U, ∀ x ∈ K, ContinuousAt f (p, x)) :
    ContinuousOn (family K f) U :=
  ContinuousMap.continuousOn_mkD_restrict_of_uncurry (fun p x => f (p, x)) 0
    (fun z hz => (hf z.1 hz.1 z.2 hz.2).continuousWithinAt)

/-- Partial derivative in the parameter, as a continuous linear map. -/
def firstDerivative (f : P × X → F) (z : P × X) : P →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P X)

theorem hasFDerivAt_slice {p : P} {x : X} {f : P × X → F}
    (hf : DifferentiableAt ℝ f (p, x)) :
    HasFDerivAt (fun y => f (y, x)) (firstDerivative f (p, x)) p :=
  hf.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p))


theorem smooth_firstDerivative {z : P × X} {f : P × X → F} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (firstDerivative f) z :=
  (hf.fderiv_right (by simp)).clm_comp contDiffAt_const

variable {U : Set P} {K : Set X} [CompactSpace K]

theorem family_hasFDerivAt {p : P} (hU : IsOpen U) (hp : p ∈ U) {f : P × X → F}
    (hf : ∀ q ∈ U, ∀ x ∈ K, ContDiffAt ℝ ∞ f (q, x)) :
    HasFDerivAt (family K f) (applyFamily (family K (firstDerivative f) p)) p := by
  have hd := fun q hq x hx => smooth_firstDerivative (hf q hq x hx)
  have hc := continuousOn_family (fun q hq x hx => (hd q hq x hx).continuousAt)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ q in 𝓝 p, q ∈ U ∧
      ‖family K (firstDerivative f) q - family K (firstDerivative f) p‖ < ε := by
    have hcont := hc.continuousAt (hU.mem_nhds hp)
    have he' := Metric.tendsto_nhds.mp hcont.tendsto ε hε
    simp only [dist_eq_norm] at he'
    exact (hU.eventually_mem hp).and he'
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [ball_mem_nhds p hr] with q hq
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hbound (s) (hs : s ∈ ball p r) :
      ‖firstDerivative f (s,x.val) - firstDerivative f (p,x.val)‖ ≤ ε := by
    have h := (family K (firstDerivative f) s - family K (firstDerivative f) p).norm_coe_le_norm x
    change ‖family K (firstDerivative f) s x - family K (firstDerivative f) p x‖ ≤ _ at h
    rw [family_apply (fun y hy => (hd s (hsub hs).1 y hy).continuousAt),
      family_apply (fun y hy => (hd p hp y hy).continuousAt)] at h
    exact h.trans (hsub hs).2.le
  have hy (s) (hs : s ∈ ball p r) :
      HasFDerivWithinAt (fun q => f (q, x.val)) (firstDerivative f (s,x.val)) (ball p r) s :=
    (hasFDerivAt_slice ((hf s (hsub hs).1 x x.property).differentiableAt (by simp))).hasFDerivWithinAt
  change ‖family K f q x - family K f p x -
    family K (firstDerivative f) p x (q - p)‖ ≤ ε * ‖q - p‖
  rw [family_apply (fun y hy => (hf q (hsub hq).1 y hy).continuousAt),
      family_apply (fun y hy => (hf p hp y hy).continuousAt),
      family_apply (fun y hy => (hd p hp y hy).continuousAt)]
  exact (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hy hbound (mem_ball_self hr) hq


theorem contDiffOn_family_nat (m : ℕ) (hU : IsOpen U) {f : P × X → F}
    (hf : ∀ p ∈ U, ∀ x ∈ K, ContDiffAt ℝ ∞ f (p, x)) :
    ContDiffOn ℝ m (family K f) U := by
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_family fun p hp x hx => (hf p hp x hx).continuousAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (family_hasFDerivAt hU hp hf).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hd := ih (fun p hp x hx => smooth_firstDerivative (hf p hp x hx))
    have h : ContDiffOn ℝ m (applyFamily ∘ family K (firstDerivative f)) U :=
      (applyFamily (K := K) (P := P) (F := F)).contDiff.comp_contDiffOn hd
    exact h.congr fun p hp => (family_hasFDerivAt hU hp hf).fderiv

theorem smooth_family (hU : IsOpen U) {f : P × X → F}
    (hf : ∀ p ∈ U, ∀ x ∈ K, ContDiffAt ℝ ∞ f (p, x)) :
    ContDiffOn ℝ ∞ (family K f) U :=
  contDiffOn_infty.mpr fun m => contDiffOn_family_nat m hU hf

end YauGap.Regularity
