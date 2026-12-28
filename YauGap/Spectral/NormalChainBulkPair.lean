module

public import YauGap.Normal.SmoothGraph
public import YauGap.Limit.Poisson

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Normal YauGap.Limit YauGap.Resolvent YauGap.Harmonic YauGap.Geometry

variable {n : ℕ} {M : Set (E (n+2))}

/-- The actual graph relation (Ng=rq) gives the bounded inverse
relation on centered surface (L^2). -/
theorem normal_chain_pair_inverse (hM : Hypersurface M) {r : ℝ} (hr : 0 < r)
    (g q : testSpace hM) (h : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    (inverseNormal hM).op (embed hM q) = r⁻¹ • embed hM g := by
  obtain ⟨p, hp, hP⟩ := h
  have hp' : p = r • embed hM q := Subtype.ext hp
  rw [hp', (centered hM).orthogonalProjectionOnto_mem_subspace_eq_self] at hP
  calc
    _ = r⁻¹ • ((inverseNormal hM).op (r • embed hM q)) := by
      rw [map_smul, inv_smul_smul₀ hr.ne']
    _ = _ := by rw [hP]

/-- The volume-centered part of the extension divided by (sqrt r)
is the actual spherical Poisson solution with charge (sqrt r,q). -/
noncomputable def normalChainBulkJet (hM : Hypersurface M) (r : ℝ) (q : testSpace hM) :
    sphereMeanZeroSpace n :=
  spherePoissonJet hM (Real.sqrt r • (embed hM q).val)

theorem normal_chain_bulk_gradient (hM : Hypersurface M) (r : ℝ) (q : testSpace hM) :
    sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val =
      Real.sqrt r • bulkGradient hM (embed hM q) := by
  rw [normalChainBulkJet, map_smul]
  change sideGradientL2 (unitSphere n)
    (Real.sqrt r • (spherePoissonJet hM (embed hM q).val).val) = _
  rw [map_smul]

/-- The normalized spherical Dirichlet energy is the neighboring
boundary pairing, with the same area convention throughout. -/
theorem normal_chain_bulk_gradient_energy (hM : Hypersurface M) {r : ℝ} (hr : 0 < r)
    (g q : testSpace hM) (h : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    ‖sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val‖^2 =
      ⟪embed hM g, embed hM q⟫_ℝ := by
  rw [normal_chain_bulk_gradient, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    Real.sq_sqrt hr.le, ← real_inner_self_eq_norm_sq, ← inner_inverse hM]
  change r * ⟪embed hM q, (inverseNormal hM).op (embed hM q)⟫_ℝ = _
  have hSmul : ⟪embed hM q, r⁻¹ • embed hM g⟫_ℝ =
      r⁻¹ * ⟪embed hM q, embed hM g⟫_ℝ := by
    change ⟪(embed hM q).val, r⁻¹ • (embed hM g).val⟫_ℝ =
      r⁻¹ * ⟪(embed hM q).val, (embed hM g).val⟫_ℝ
    exact real_inner_smul_right (embed hM q).val (embed hM g).val r⁻¹
  rw [normal_chain_pair_inverse hM hr g q h, hSmul, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul]
  exact real_inner_comm _ _

theorem normal_chain_bulk_gradient_bound (hM : Hypersurface M) {r : ℝ} (hr : 0 < r)
    (g q : testSpace hM) (h : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    ‖sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val‖^2 ≤
      ‖embed hM g‖ * ‖embed hM q‖ :=
  (normal_chain_bulk_gradient_energy hM hr g q h).le.trans (real_inner_le_norm _ _)

/-- The only difference between the volume-centered representative
and the prescribed smooth surface trace is a scalar offset. -/
theorem normal_chain_bulk_trace (hM : Hypersurface M) {r : ℝ} (hr : 0 < r)
    (g q : testSpace hM) (h : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    ∃ c : ℝ, sphereJetTrace hM (normalChainBulkJet hM r q) =
      (Real.sqrt r)⁻¹ • (embed hM g).val + c • surfaceOneL2 hM := by
  have hInv := normal_chain_pair_inverse hM hr g q h
  have hPair : IsNormalPair hM (r⁻¹ • (embed hM g).val) (embed hM q).val := by
    refine ⟨embed hM q, rfl, ?_⟩
    rw [map_smul, (centered hM).orthogonalProjectionOnto_mem_subspace_eq_self]
    exact hInv
  obtain ⟨_, c, hc⟩ := (pair_iff_potential hM _ _).mp hPair
  refine ⟨Real.sqrt r * c, ?_⟩
  have hs : Real.sqrt r * r⁻¹ = (Real.sqrt r)⁻¹ := by
    field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne']
    exact Real.sq_sqrt hr.le
  rw [normalChainBulkJet, map_smul, map_smul, hc, smul_add, smul_smul, smul_smul, hs]

/-- On smooth spherical tests the normalized charge has zero volume
compensation since the neighboring trace is centered. -/
theorem normal_chain_bulk_weak (hM : Hypersurface M) (r : ℝ) (q : testSpace hM)
    (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ x, ⟪sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val x,
      roundGradient f x⟫_ℝ ∂sphereVolume n) =
        ∫ x, (Real.sqrt r • (embed hM q).val) x * f x ∂surfaceMeasure M := by
  let Q := Real.sqrt r • embed hM q
  have hMean := centered_mean hM Q
  have hW := spherePoissonJet_weak_of_hypersurface hM Q.val f hf
  rw [spherePoissonCompensation, hMean, zero_div, zero_mul, sub_zero] at hW
  exact hW

end YauGap.Spectral
