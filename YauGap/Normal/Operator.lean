module

public import YauGap.Normal.Graph
public import YauGap.Normal.Inverse
public import YauGap.Normal.Resolvent

/-! # Self-adjoint normal operator obtained from the sphere potential -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Normal

open Resolvent Limit Harmonic

variable {n : ℕ} {M : Set (E (n+2))}

def N (hM : Hypersurface M) : ScalarL2 M →ₗ.[ℝ] ScalarL2 M :=
  Reciprocal.operator (centered hM) (inverseNormal hM)

def IsNormalPair (hM : Hypersurface M) (x p : ScalarL2 M) : Prop :=
  Reciprocal.pair (centered hM) (inverseNormal hM) x p

theorem N_selfAdjoint (hM : Hypersurface M) : IsSelfAdjoint (N hM) :=
  Reciprocal.selfAdjoint _ _

theorem N_pair (hM : Hypersurface M) (x : (N hM).domain) :
    IsNormalPair hM x.val (N hM x) := Reciprocal.spec _ _ x

theorem N_graph (hM : Hypersurface M) (x p : ScalarL2 M) :
    IsNormalPair hM x p ↔ ∃ hx : x ∈ (N hM).domain, N hM ⟨x,hx⟩ = p := by
  constructor
  · intro h
    have hx := (Reciprocal.domain_iff (centered hM) (inverseNormal hM) x).mpr ⟨p,h⟩
    exact ⟨hx, Reciprocal.unique _ _ (N_pair hM ⟨x,hx⟩) h⟩
  · rintro ⟨hx,rfl⟩
    exact N_pair hM ⟨x,hx⟩

theorem N_nonnegative (hM : Hypersurface M) (x : (N hM).domain) :
    0 ≤ ⟪N hM x,x.val⟫_ℝ :=
  Reciprocal.nonnegative _ _ (N_pair hM x)

theorem N_kernel (hM : Hypersurface M) (x : ScalarL2 M) :
    IsNormalPair hM x 0 ↔ ∃ c : ℝ, c • surfaceOneL2 hM = x := by
  rw [IsNormalPair, Reciprocal.kernel, centered, Submodule.orthogonal_orthogonal,
    Submodule.mem_span_singleton]

theorem N_mode (hM : Hypersurface M) (i : (inverseNormal hM).SpectralIndex) :
    IsNormalPair hM ((inverseNormal hM).spectralBasis i).val
      (i.1⁻¹ • ((inverseNormal hM).spectralBasis i).val) := by
  let T := inverseNormal hM
  refine ⟨i.1⁻¹ • T.spectralBasis i,rfl,?_⟩
  rw [map_smul, T.op_spectralBasis, inv_smul_smul₀ (T.spectralValue_pos i).ne',
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem N_resolvent (hM : Hypersurface M) (s : ℝ) (x : centered hM) :
    IsNormalPair hM ((inverseNormal hM).P s x).val ((inverseNormal hM).flux s x).val :=
  ⟨_,rfl, ((centered hM).orthogonalProjectionOnto_mem_subspace_eq_self _).symm⟩

theorem projection_zero (hM : Hypersurface M) (x : ScalarL2 M) :
    (centered hM).orthogonalProjectionOnto x = 0 ↔ ∃ c : ℝ, c • surfaceOneL2 hM = x := by
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, centered,
    Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]

theorem pair_iff_potential (hM : Hypersurface M) (x p : ScalarL2 M) :
    IsNormalPair hM x p ↔ p ∈ centered hM ∧ ∃ c : ℝ,
      sphereJetTrace hM (spherePoissonJet hM p) = x + c • surfaceOneL2 hM := by
  let P := (centered hM).orthogonalProjectionOnto
  constructor
  · rintro ⟨q,rfl,hq⟩
    change P (sphereJetTrace hM (spherePoissonJet hM q.val)) = P x at hq
    have h := (projection_zero hM _).mp ((map_sub P _ _).trans (sub_eq_zero.mpr hq))
    obtain ⟨c,hc⟩ := h
    exact ⟨q.property,c,by rw [hc, add_sub_cancel]⟩
  · rintro ⟨hp,c,hc⟩
    refine ⟨⟨p,hp⟩,rfl,?_⟩
    change P (sphereJetTrace hM (spherePoissonJet hM p)) = P x
    rw [hc, map_add, show P (c • surfaceOneL2 hM) = 0 from (projection_zero hM _).mpr
      ⟨c,rfl⟩, add_zero]

theorem robin_condition (hM : Hypersurface M) {s : ℝ} (hs : 0 < s)
    {a : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (x : centered hM)
    (hx : x.val = surfaceL2 hM a ha.continuous) :
    ∃ b : E (n+2) → ℝ, ∃ hb : ContDiff ℝ ∞ b,
      sphereJetTrace hM (spherePoissonJet hM ((inverseNormal hM).flux s x).val) +
        s • ((inverseNormal hM).flux s x).val = surfaceL2 hM b hb.continuous := by
  obtain ⟨c,hc⟩ := ((pair_iff_potential hM _ _).mp (N_resolvent hM s x)).2
  refine ⟨fun y => a y + c,ha.add contDiff_const,?_⟩
  have hsplit := congrArg Subtype.val ((inverseNormal hM).split hs x)
  change ((inverseNormal hM).P s x).val + s • ((inverseNormal hM).flux s x).val = x.val at hsplit
  rw [hc, add_right_comm, hsplit, hx, surfaceL2_add hM ha.continuous
    (show Continuous (fun _ : E (n+2) => c) from continuous_const), const_surfaceL2]

end YauGap.Normal
