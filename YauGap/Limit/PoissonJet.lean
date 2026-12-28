module

public import YauGap.Harmonic.SideJet
public import YauGap.Harmonic.Variational

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Limit

open Harmonic

variable {n : ℕ}

abbrev SphereJet (n : ℕ) := SideJetSpace (unitSphere n)

theorem sideMeasure_unitSphere (n : ℕ) : sideMeasure (unitSphere n) = sphereVolume n :=
  Measure.restrict_restrict_of_subset Subset.rfl

theorem sphereVolume_mass_pos (n : ℕ) : 0 < (sphereVolume n).real univ := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  let x := EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0
  have hx : x ∈ unitSphere n := (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).orthonormal.norm_eq_one 0
  exact ENNReal.toReal_pos (sphereVolume_pos_of_mem_open isOpen_univ hx (mem_univ x)).ne'
    (measure_ne_top _ _)

abbrev SmoothSphereTests (n : ℕ) : Submodule ℝ (E (n + 2) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E (n + 2) => (0 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (fun x => f x + g x)
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ (fun x => c * f x)
    exact contDiff_const.mul (show ContDiff ℝ ∞ f from hf)

theorem SmoothSphereTests.smooth (f : SmoothSphereTests n) : ContDiff ℝ ∞ f.val :=
  f.property

def sphereTestIntegral (n : ℕ) : SmoothSphereTests n →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂sphereVolume n
  map_add' f g := integral_add
    (integrable_sphereVolume_of_continuous (SmoothSphereTests.smooth f).continuous)
    (integrable_sphereVolume_of_continuous (SmoothSphereTests.smooth g).continuous)
  map_smul' c f := integral_const_mul c f.val

abbrev CenteredSphereTests (n : ℕ) := (sphereTestIntegral n).ker

/-- Centering a smooth ambient test preserves its spherical gradient and gives zero
integral against the actual round volume. -/
def centerSphereTest (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) : CenteredSphereTests n :=
  let c := (∫ x, f x ∂sphereVolume n) / (sphereVolume n).real univ
  ⟨⟨fun x => f x - c, show ContDiff ℝ ∞ (fun x => f x - c) from hf.sub contDiff_const⟩, by
    let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
    change (∫ x, (f x - c) ∂sphereVolume n) = 0
    rw [integral_sub (integrable_sphereVolume_of_continuous hf.continuous) (integrable_const c),
      integral_const, smul_eq_mul, mul_comm, div_mul_cancel₀ _ (sphereVolume_mass_pos n).ne',
      sub_self]⟩

def smoothSphereJet (n : ℕ) : SmoothSphereTests n →ₗ[ℝ] SphereJet n where
  toFun f := sideJetL2 (unitSphere n) f.val (SmoothSphereTests.smooth f)
  map_add' f g := sideJetL2_add (SmoothSphereTests.smooth f) (SmoothSphereTests.smooth g)
  map_smul' c f := sideJetL2_const_mul (SmoothSphereTests.smooth f) c

def centeredSphereJet (n : ℕ) : CenteredSphereTests n →ₗ[ℝ] SphereJet n :=
  (smoothSphereJet n).comp (sphereTestIntegral n).ker.subtype

def sphereMeanZeroSpace (n : ℕ) : Submodule ℝ (SphereJet n) :=
  (centeredSphereJet n).range.topologicalClosure

instance (n : ℕ) : CompleteSpace (sphereMeanZeroSpace n) :=
  (centeredSphereJet n).range.isClosed_topologicalClosure.isComplete.completeSpace_coe

def centeredSphereJetIn (n : ℕ) : CenteredSphereTests n →ₗ[ℝ] sphereMeanZeroSpace n :=
  (centeredSphereJet n).codRestrict (sphereMeanZeroSpace n)
    fun f => (centeredSphereJet n).range.le_topologicalClosure (LinearMap.mem_range_self _ f)

theorem denseRange_centeredSphereJetIn (n : ℕ) : DenseRange (centeredSphereJetIn n) := by
  let V := (centeredSphereJet n).range
  have hD : DenseRange (Set.inclusion V.le_topologicalClosure) :=
    (denseRange_inclusion_iff V.le_topologicalClosure).2 subset_rfl
  intro y
  refine closure_mono ?_ (hD y)
  rintro _ ⟨q, rfl⟩
  obtain ⟨f, hf⟩ := q.property
  exact ⟨f, Subtype.ext hf⟩

def sphereValueL2 (n : ℕ) :
    SphereJet n →L[ℝ] Lp ℝ 2 (sideMeasure (unitSphere n)) :=
  (WithLp.fstL 2 ℝ ℝ (E (n + 2))).compLpL 2 (sideMeasure (unitSphere n))

theorem sphereValueL2_smooth_ae (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (sphereValueL2 n (sideJetL2 (unitSphere n) f hf) : E (n + 2) → ℝ)
      =ᵐ[sideMeasure (unitSphere n)] f := by
  filter_upwards [(WithLp.fstL 2 ℝ ℝ (E (n + 2))).coeFn_compLpL (sideJetL2 (unitSphere n) f hf),
    sideJetL2_ae (D := unitSphere n) f hf] with x hx hy
  exact hx.trans (congrArg (WithLp.fstL 2 ℝ ℝ (E (n + 2))) hy)

theorem sphereMeanZero_integral (p : sphereMeanZeroSpace n) :
    (∫ x, sphereValueL2 n p.val x ∂sideMeasure (unitSphere n)) = 0 := by
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  let one : Lp ℝ 2 (sideMeasure (unitSphere n)) := Lp.const _ _ 1
  have hOne := Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := sideMeasure (unitSphere n)) (c := (1 : ℝ))
  have heq (q : SphereJet n) :
      ⟪one, sphereValueL2 n q⟫_ℝ = ∫ x, sphereValueL2 n q x ∂sideMeasure (unitSphere n) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hOne] with x hx
    change one x = 1 at hx
    rw [hx, Real.inner_apply, one_mul]
  let S : Set (SphereJet n) := {q | ⟪one, sphereValueL2 n q⟫_ℝ = 0}
  have hclosed : IsClosed S := isClosed_eq ((innerSL ℝ one).continuous.comp (sphereValueL2 n).continuous)
    continuous_const
  have htest : ((centeredSphereJet n).range : Set (SphereJet n)) ⊆ S := by
    rintro _ ⟨f, rfl⟩
    change ⟪one, sphereValueL2 n (sideJetL2 (unitSphere n) f.val.val (SmoothSphereTests.smooth f.val))⟫_ℝ = 0
    rw [heq, integral_congr_ae (sphereValueL2_smooth_ae _ _), sideMeasure_unitSphere]
    exact f.property
  exact (heq p.val).symm.trans (closure_minimal htest hclosed p.property)

theorem sphereMeanZero_coercive (n : ℕ) :
    IsCoercive (variationForm (sideGradientL2 (unitSphere n)) (sphereMeanZeroSpace n)) := by
  obtain ⟨C, hC, hP⟩ := sphere_poincare n
  let c := (C + 1)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hcEq : c * (C + 1) = 1 := inv_mul_cancel₀ (by positivity)
  apply coercive_variationForm (sideGradientL2 (unitSphere n)) (sphereMeanZeroSpace n) hc
  let S : Set (SphereJet n) := {p | c * ‖p‖ ^ 2 ≤ ‖sideGradientL2 (unitSphere n) p‖ ^ 2}
  have hS : IsClosed S := isClosed_le (continuous_const.mul (continuous_norm.pow 2))
    ((sideGradientL2 (unitSphere n)).continuous.norm.pow 2)
  have htest : ((centeredSphereJet n).range : Set (SphereJet n)) ⊆ S := by
    rintro _ ⟨f, rfl⟩
    change c * ‖sideJetL2 (unitSphere n) f.val.val (SmoothSphereTests.smooth f.val)‖ ^ 2 ≤
      ‖sideGradientL2 (unitSphere n) (sideJetL2 (unitSphere n) f.val.val (SmoothSphereTests.smooth f.val))‖ ^ 2
    rw [sideJetL2_norm_sq, sideGradientL2_sideJetL2_norm_sq, sideMeasure_unitSphere]
    let A := ∫ x, ‖Geometry.roundGradient f.val.val x‖ ^ 2 ∂sphereVolume n
    calc
      c * ((∫ x, f.val.val x ^ 2 ∂sphereVolume n) + A) ≤ c * (C * A + A) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hP f.val.val (SmoothSphereTests.smooth f.val) f.property) A) hc.le
      _ = A := by rw [← add_one_mul, ← mul_assoc, hcEq, one_mul]
  exact fun p => closure_minimal htest hS p.property

end YauGap.Limit
