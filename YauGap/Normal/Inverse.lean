module

public import YauGap.Normal.Centered
public import YauGap.Normal.TraceCompact
public import YauGap.Normal.CompactBasis
public import YauGap.Limit.PoissonLoad

/-! # The compact inverse normal operator on centered boundary data

Solve the sphere Poisson equation with a hypersurface charge and remove
the mean of the resulting boundary trace. The bulk normalization and
the surface normalization are kept distinct.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Metric
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Normal

open Resolvent Limit Harmonic

variable {n : ℕ} {M : Set (E (n+2))}

theorem trace_compact_operator (hM : Hypersurface M) : IsCompactOperator (sphereJetTrace hM) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact (sphereJetTrace hM).toLinearMap
    zero_lt_one).mpr ⟨_, trace_compact hM, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hp' : ‖p‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hp
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_centeredSphereJetIn n p)
  apply isClosed_closure.mem_of_tendsto ((sphereJetTrace hM).continuous.continuousAt.tendsto.comp ht)
  filter_upwards [ht.norm.eventually_lt_const (show ‖p‖ < 2 by linarith)] with j hj
  obtain ⟨g,hg⟩ := hq j
  apply subset_closure
  change sphereJetTrace hM (q j) ∈ traces hM
  rw [← hg, sphereJetTrace_centered hM (trace_bound hM)]
  rw [← hg] at hj
  refine ⟨g.val.val, SmoothSphereTests.smooth g.val, rfl, ?_⟩
  change ‖centeredSphereJetIn n g‖ ^ 2 ≤ 4
  nlinarith [norm_nonneg (centeredSphereJetIn n g)]

def inverseOp (hM : Hypersurface M) : centered hM →L[ℝ] centered hM :=
  (centered hM).orthogonalProjectionOnto.comp ((sphereJetTrace hM).comp
    ((spherePoissonJet hM).comp (centered hM).subtypeL))

theorem compact_inverse (hM : Hypersurface M) : IsCompactOperator (inverseOp hM) :=
  ((trace_compact_operator hM).comp_clm
    ((spherePoissonJet hM).comp (centered hM).subtypeL)).clm_comp (centered hM).orthogonalProjectionOnto

abbrev bulkGradient (hM : Hypersurface M) (x : centered hM) :=
  sideGradientL2 (unitSphere n) (spherePoissonJet hM x.val).val

theorem inner_inverse (hM : Hypersurface M) (x y : centered hM) :
    ⟪x,inverseOp hM y⟫_ℝ = ⟪bulkGradient hM x,bulkGradient hM y⟫_ℝ := by
  change ⟪x,(centered hM).orthogonalProjectionOnto
    (sphereJetTrace hM (spherePoissonJet hM y.val))⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact (spherePoissonJet_pairing hM x.val (spherePoissonJet hM y.val)).symm

theorem symmetric_inverse (hM : Hypersurface M) : (inverseOp hM).IsSymmetric := by
  intro x y
  change ⟪inverseOp hM x,y⟫_ℝ = ⟪x,inverseOp hM y⟫_ℝ
  rw [real_inner_comm, inner_inverse, inner_inverse, real_inner_comm]

theorem pairing_on_test (hM : Hypersurface M) (x : centered hM)
    (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ⟪bulkGradient hM x, sideGradientL2 (unitSphere n)
      (centeredSphereJetIn n (centerSphereTest f hf)).val⟫_ℝ =
      ⟪x.val,surfaceL2 hM f hf.continuous⟫_ℝ := by
  refine (spherePoissonJet_pairing hM x.val (centeredSphereJetIn n (centerSphereTest f hf))).trans ?_
  rw [sphereJetTrace_centered hM (trace_bound hM)]
  exact center_test_inner hM x f hf
    ((∫ y, f y ∂sphereVolume n) / (sphereVolume n).real univ)

theorem positive_inverse (hM : Hypersurface M) (x : centered hM) (hx : x ≠ 0) :
    0 < ⟪x,inverseOp hM x⟫_ℝ := by
  rw [inner_inverse, real_inner_self_eq_norm_sq]
  apply sq_pos_of_ne_zero
  intro h
  have hzero := norm_eq_zero.mp h
  apply hx
  apply Subtype.ext
  exact scalar_eq_zero_of_tests hM fun f hf => by
    rw [← pairing_on_test hM x f hf, hzero, inner_zero_left]

def inverseNormal (hM : Hypersurface M) : PositiveCompact (centered hM) :=
  ⟨inverseOp hM, compact_inverse hM, symmetric_inverse hM, positive_inverse hM⟩

end YauGap.Normal
