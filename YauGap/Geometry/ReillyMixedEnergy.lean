module

public import YauGap.Geometry.ReillyClassical

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- The mixed bulk Dirichlet energy of two smooth harmonic extensions is the pairing
of the first trace with the second normal charge. -/
theorem classical_twoSided_mixedEnergy (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {u v : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ}
    (hu : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (u s) q)
    (hv : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (v s) q)
    (hvE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (v s) y y = 0)
    (hvL : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (v s) q = 0)
    (hTrace : ∀ s, EqOn (u s) a M) :
    (∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (fun s q => ⟪gradient (u s) q, gradient (v s) q⟫_ℝ) q ∂μHE[n + 1]) =
      ∫ q in M, a q * sphereTraceCharge M c v q ∂μHE[n] := by
  let B (s : Bool) := fun q => u s q • sphereProjectedGradient (v s) q
  have hB (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (B s) q := (hu s q hq).smul (contDiffAt_sphereProjectedGradient_of_contDiffAt (hv s q hq))
  have hBt (s : Bool) (q : LocalAmbient n) (hq : ‖q‖ = 1) : ⟪q, B s q⟫_ℝ = 0 := by
    simp only [B, real_inner_smul_right, inner_sphereProjectedGradient_position hq, mul_zero]
  have hSt := integral_sphereRegions_stokes hM hc hB hBt (g := fun _ => 1) contDiff_const
  have hConst : fderiv ℝ (fun _ : LocalAmbient n => (1 : ℝ)) = 0 := by
    funext q
    exact (hasFDerivAt_const (𝕜 := ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest, hConst, Pi.zero_apply, zero_apply, add_zero,
    one_mul] at hSt
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  have hΩ : MeasurableSet Ω := isClosed_sphere.measurableSet.diff hM.1.measurableSet
  let En := fun s q => ⟪gradient (u s) q, gradient (v s) q⟫_ℝ
  have hEq (s : Bool) : EqOn (sphereDivergence (B s)) (En s) (Separation.region M c s) := by
    intro q hq
    have hq1 : ‖q‖ = 1 := by
      simpa only [Separation.Round, mem_sphere, dist_zero_right] using (Separation.region_subset M c s hq).1
    have huc := hu s q (subset_closure hq)
    have hvc := hv s q (subset_closure hq)
    have hve := hvE s q (subset_closure hq)
    have hVT := (real_inner_comm _ _).trans (inner_sphereProjectedGradient_position (f := v s) hq1)
    change sphereDivergence (fun y => u s y • sphereProjectedGradient (v s) y) q =
      ⟪gradient (u s) q, gradient (v s) q⟫_ℝ
    rw [sphereDivergence_smul ((contDiffAt_sphereProjectedGradient_of_contDiffAt hvc).differentiableAt (by simp))
      (huc.differentiableAt (by simp)) hVT,
      sphereDivergence_sphereProjectedGradient_of_radial hq1 (hvc.of_le (by simp)) hve,
      hvL s q hq, mul_zero, zero_add, sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero
        hve.self_of_nhds, inner_gradient_left]
  have hBulk : EqOn (glueSphereRegions M c (sphereDivergence ∘ B)) (glueSphereRegions M c En) Ω := by
    intro q hq
    have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
      rwa [Separation.region_union]
    have hOne (s : Bool) (hqs : q ∈ Separation.region M c s) :
        glueSphereRegions M c (sphereDivergence ∘ B) q = glueSphereRegions M c En q := by
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ B) s hqs, eqOn_glueSphereRegions En s hqs]
      exact hEq s hqs
    exact hq'.elim (hOne false) (hOne true)
  have hFlux : EqOn (sphereRegionJump M c B) (fun q => a q * sphereTraceCharge M c v q) M := by
    intro q hq
    have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (outwardSphereNormal_spec hM hc hq).2.2.1
    change ⟪u false q • roundGradient (v false) q - u true q • roundGradient (v true) q,
      outwardSphereNormal M c q⟫_ℝ = a q * sphereTraceCharge M c v q
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hTrace false hq, hTrace true hq,
      inner_roundGradient_of_tangent _ hOrth, inner_roundGradient_of_tangent _ hOrth,
      sphereTraceCharge, map_neg]
    ring
  rw [setIntegral_congr_fun hΩ hBulk, setIntegral_congr_fun hM.1.measurableSet hFlux] at hSt
  exact hSt

end

end YauGap.Geometry
