module

public import YauGap.Limit.PoissonRegions

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Harmonic Geometry Separation

variable {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}

/-- Equality of the two traces identifies their gradient difference along every tangent
direction to the sphere with the scalar conormal jump. -/
theorem sphereDirectionalJump_eq_normalCharge
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ} (htrace : EqOn (f false) (f true) M)
    {q w : E (n + 2)} (hq : q ∈ M) (hw : ⟪w, q⟫_ℝ = 0)
    (hf : ∀ s, DifferentiableAt ℝ (f s) q) :
    fderiv ℝ (f false) q w - fderiv ℝ (f true) q w =
      sphereRegionJump M c (roundGradient ∘ f) q * ⟪w, outwardSphereNormal M c q⟫_ℝ := by
  obtain ⟨U, X, hX, x, hx, rfl⟩ := hM.2.2.2.1 q hq
  let ν := outwardSphereNormal M c (X x)
  have hN := outwardSphereNormal_spec hM hc hq
  have hNmem := (normalComponents_at_chart hX hx ν).mp ⟨hN.2.1, hN.2.2.1⟩
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hX.1.mem_nhds hx
  have hxM y hy : X y ∈ M := Area.patch_image_subset hX Subset.rfl ⟨y, hy, rfl⟩
  have hXd := (hX.2.1.contDiffAt hU).differentiableAt (by simp)
  have hs := hU.mono fun y hy => hM.2.2.1 _ (hxM y hy)
  have htr : f false ∘ X =ᶠ[𝓝 x] f true ∘ X := hU.mono fun y hy => htrace (hxM y hy)
  have hD := htr.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hf false) hXd, fderiv_comp x (hf true) hXd] at hD
  have hp : ∃ u : E n, fderiv ℝ X x u = tangentProjection X x w :=
    Submodule.starProjection_apply_mem (LinearMap.range (fderiv ℝ X x).toLinearMap) w
  obtain ⟨u, hu⟩ := hp
  have heq : fderiv ℝ (f false) (X x) (tangentProjection X x w) =
      fderiv ℝ (f true) (X x) (tangentProjection X x w) := by
    rw [← hu]
    exact DFunLike.congr_fun hD u
  have hνt : ⟪X x, ν⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hN.2.2.1
  have hJ : sphereRegionJump M c (roundGradient ∘ f) (X x) =
      fderiv ℝ (f false) (X x) ν - fderiv ℝ (f true) (X x) ν := by
    simp only [sphereRegionJump, comp_apply, ← show ν = outwardSphereNormal M c (X x) from rfl,
      inner_sub_left, inner_roundGradient_of_tangent _ hνt]
  have hproj := sphereTangent_decompose hXd hs (hX.2.2.1 x hx) hN.1 hNmem hw
  nth_rw 1 2 [hproj]
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, heq, hJ,
    ← show ν = outwardSphereNormal M c (X x) from rfl, real_inner_comm w ν]
  ring

/-- Testing the divergence of each scalar piece times a single tangent field gives the
paired volume identity, with the outward jump on the actual interface area. -/
theorem sphereDirectionalStokes
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    {W : E (n + 2) → E (n + 2)} (hW : ContDiff ℝ ∞ W)
    (hWt : ∀ q, ‖q‖ = 1 → ⟪W q, q⟫_ℝ = 0)
    {φ : E (n + 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ q, glueSphereRegions M c (fun s y => fderiv ℝ (f s) y (W y)) q * φ q +
      glueSphereRegions M c f q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q)
      ∂sphereVolume n) =
      ∫ q, φ q * ((f false q - f true q) * ⟪W q, outwardSphereNormal M c q⟫_ℝ)
        ∂surfaceMeasure M := by
  let B (s : Bool) (q : E (n + 2)) := f s q • W q
  have hB s q hq : ContDiffAt ℝ ∞ (B s) q := (hf s q hq).smul hW.contDiffAt
  have hTan s q (hq : ‖q‖ = 1) : ⟪q, B s q⟫_ℝ = 0 := by
    change ⟪q, f s q • W q⟫_ℝ = 0
    rw [real_inner_smul_right, real_inner_comm (W q) q, hWt q hq, mul_zero]
  have h := integral_sphereRegions_stokes hM hc hB hTan hφ
  have hside (s : Bool) :
      EqOn (sphereDivergenceTest (glueSphereRegions M c B)
        (glueSphereRegions M c (sphereDivergence ∘ B)) φ)
        (fun q => glueSphereRegions M c (fun s y => fderiv ℝ (f s) y (W y)) q * φ q +
          glueSphereRegions M c f q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q))
        (region M c s) := by
    intro q hq
    have hqS : ‖q‖ = 1 := by
      simpa only [Round, mem_sphere, dist_zero_right] using (region_subset M c s hq).1
    have hdiff := (hf s q (subset_closure hq)).differentiableAt (by simp)
    change sphereDivergenceTest (glueSphereRegions M c B)
      (glueSphereRegions M c (sphereDivergence ∘ B)) φ q =
      glueSphereRegions M c (fun s y => fderiv ℝ (f s) y (W y)) q * φ q +
        glueSphereRegions M c f q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q)
    rw [sphereDivergenceTest, eqOn_glueSphereRegions B s hq,
      eqOn_glueSphereRegions (sphereDivergence ∘ B) s hq,
      eqOn_glueSphereRegions (fun s y => fderiv ℝ (f s) y (W y)) s hq,
      eqOn_glueSphereRegions f s hq]
    change φ q * sphereDivergence (fun y => f s y • W y) q +
      fderiv ℝ φ q (f s q • W q) = _
    rw [sphereDivergence_smul (hW.differentiable (by simp) q) hdiff (hWt q hqS), map_smul,
      smul_eq_mul]
    ring
  have hΩ : EqOn _ _ (sphere 0 1 \ M) := (region_union M c) ▸ ((hside false).union (hside true))
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hΩ] at h
  change (∫ q, _ ∂(μHE[n + 1] : Measure (E (n + 2))).restrict (sphere 0 1 \ M)) =
    (∫ q, φ q * sphereRegionJump M c B q ∂surfaceMeasure M) at h
  rw [sphereVolume_eq_twoSided hM] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
  simp only [sphereRegionJump, B, ← sub_smul, real_inner_smul_left]

/-- A common value trace gives the first derivative identity with zero interface term. -/
theorem sphereDirectionalStokes_first
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M)
    {W : E (n + 2) → E (n + 2)} (hW : ContDiff ℝ ∞ W)
    (hWt : ∀ q, ‖q‖ = 1 → ⟪W q, q⟫_ℝ = 0)
    {φ : E (n + 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ q, glueSphereRegions M c (fun s y => fderiv ℝ (f s) y (W y)) q * φ q +
      glueSphereRegions M c f q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q)
      ∂sphereVolume n) = 0 := by
  rw [sphereDirectionalStokes hM hc hf hW hWt hφ]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [ae_restrict_mem (μ := (μHE[n] : Measure (E (n + 2)))) hM.1.measurableSet] with q hq
  rw [htrace hq, sub_self, zero_mul, mul_zero]

/-- Testing a directional second derivative of the Poisson potential gives the square of
the same normal component in the interface integral. -/
theorem sphereDirectionalStokes_second
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {G : Lp ℝ 2 (surfaceMeasure M)} {u : sphereMeanZeroSpace n}
    (hu : IsSpherePoissonJet G u)
    {f : Bool → E (n + 2) → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (htrace : EqOn (f false) (f true) M)
    (hgradient : glueSphereRegions M c (roundGradient ∘ f)
      =ᵐ[sphereVolume n] (sideGradientL2 (unitSphere n) u.val : E (n + 2) → E (n + 2)))
    {W : E (n + 2) → E (n + 2)} (hW : ContDiff ℝ ∞ W)
    (hWt : ∀ q, ‖q‖ = 1 → ⟪W q, q⟫_ℝ = 0)
    {φ : E (n + 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (let p (s : Bool) (q : E (n + 2)) := fderiv ℝ (f s) q (W q)
     (∫ q, glueSphereRegions M c (fun s y => fderiv ℝ (p s) y (W y)) q * φ q +
        glueSphereRegions M c p q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q)
        ∂sphereVolume n) =
        ∫ q, φ q * (G q * ⟪W q, outwardSphereNormal M c q⟫_ℝ ^ 2) ∂surfaceMeasure M) := by
  let p (s : Bool) (q : E (n + 2)) := fderiv ℝ (f s) q (W q)
  have hp s q hq : ContDiffAt ℝ ∞ (p s) q :=
    ((hf s q hq).fderiv_right (by simp)).clm_apply hW.contDiffAt
  have hB s q hq : ContDiffAt ℝ ∞ ((roundGradient ∘ f) s) q :=
    contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s q hq)
  have hJump := (ae_spherePoissonJet_sources hM hc hu hB
    (fun s q hq => inner_sphereProjectedGradient_position (f := f s) hq) hgradient).2
  change (∫ q, glueSphereRegions M c (fun s y => fderiv ℝ (p s) y (W y)) q * φ q +
    glueSphereRegions M c p q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q)
    ∂sphereVolume n) = _
  rw [sphereDirectionalStokes hM hc hp hW hWt hφ]
  apply integral_congr_ae
  filter_upwards [hJump,
    ae_restrict_mem (μ := (μHE[n] : Measure (E (n + 2)))) hM.1.measurableSet] with q hj hq
  have hqd (s : Bool) : DifferentiableAt ℝ (f s) q := by
    apply (hf s q ?_).differentiableAt (by simp)
    rw [hc.region_closure hM s]
    exact Or.inr hq
  have hdir := sphereDirectionalJump_eq_normalCharge hM hc htrace hq (hWt q (hM.2.2.1 q hq)) hqd
  change p false q - p true q = _ at hdir
  rw [hdir, hj]
  ring

end YauGap.Limit
