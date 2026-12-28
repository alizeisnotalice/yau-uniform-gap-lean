module

public import YauGap.Spectral.NormalChainSphereStress
public import YauGap.Geometry.ReillyClassical

@[expose] public section

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Geometry

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- In the actual two-sided spherical geometry, the jump of the
stress flux is minus the normal charge times the derivative of the
common boundary trace. -/
theorem normal_chain_sphere_stress_boundary (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a b : LocalAmbient n → ℝ}
    (hf : ∀ s y, y ∈ M → DifferentiableAt ℝ (f s) y)
    (ha : Differentiable ℝ a) (hTrace : ∀ s, EqOn (f s) a M)
    (hb : EqOn b (sphereTraceCharge M c f) M)
    (Y : LocalAmbient n → LocalAmbient n) :
    EqOn (sphereRegionJump M c (fun s => normalChainSphereStressAction (f s) Y))
      (fun y => -b y * ⟪surfaceGradient M a y, Y y⟫_ℝ) M := by
  intro y hy
  obtain ⟨U, X, hX, x, hx, rfl⟩ := hM.2.2.2.1 y hy
  let ν := outwardSphereNormal M c (X x)
  let G := surfaceGradient M a (X x)
  let g (s : Bool) := sphereProjectedGradient (f s) (X x)
  let t (s : Bool) := ⟪ν, g s⟫_ℝ
  have hν := outwardSphereNormal_spec hM hc hy
  have hνNorm : ‖ν‖ = 1 := hν.1
  have hνmem : ν ∈ sphericalNormalSpace X x :=
    (normalComponents_at_chart hX hx ν).mp ⟨hν.2.1, hν.2.2.1⟩
  have hxM (z) (hz : z ∈ U) : X z ∈ M :=
    Area.patch_image_subset hX Subset.rfl ⟨z, hz, rfl⟩
  have hU : ∀ᶠ z in 𝓝 x, z ∈ U := hX.1.mem_nhds hx
  have hXd := (hX.2.1.contDiffAt hU).differentiableAt (by simp)
  have hS : ∀ᶠ z in 𝓝 x, ‖X z‖ = 1 := hU.mono fun z hz => hM.2.2.1 _ (hxM z hz)
  have hG : ⟪G, ν⟫_ℝ = 0 := by
    have hMem : G ∈ LinearMap.range (fderiv ℝ X x).toLinearMap := by
      change surfaceGradient M a (X x) ∈ _
      rw [surfaceGradient, surfaceTangent_eq_chart hX hx]
      exact Submodule.starProjection_apply_mem _ _
    exact (real_inner_comm _ _).trans ((Submodule.mem_orthogonal' _ _).mp hνmem.1 _ hMem)
  have hTan (s : Bool) : ⟪g s, X x⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (inner_sphereProjectedGradient_position hS.self_of_nhds)
  have hSplit (s : Bool) : g s = G + t s • ν := by
    have hTr : f s ∘ X =ᶠ[𝓝 x] a ∘ X := hU.mono fun z hz => hTrace s (hxM z hz)
    have hP := fderiv_boundaryGradientCoordinate_eq_surfaceGradient hX hx hS
      (hf s _ hy) (ha _) hTr
    rw [boundaryGradientCoordinate, fderiv_tangentCoordinate] at hP
    exact (sphereTangent_decompose hXd hS (hX.2.2.1 x hx) hνNorm hνmem (hTan s)).trans
      (congrArg (fun z => z + t s • ν) hP)
  have hPair (s : Bool) : t s = fderiv ℝ (f s) (X x) ν := by
    have hRad : ⟪X x, ν⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνmem.2
    exact (real_inner_comm _ _).trans (sphereProjectedGradient_inner_of_tangent _ hRad)
  have hJump : b (X x) = t false - t true := by
    rw [hPair false, hPair true, hb hy, sphereTraceCharge, map_neg, sub_eq_add_neg]
  have hSym (w : LocalAmbient n) :
      ⟪normalChainStress w (Y (X x)), ν⟫_ℝ =
        ⟪normalChainStress w ν, Y (X x)⟫_ℝ := by
    simp only [normal_chain_stress_apply, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm (Y (X x)) ν]
    ring
  change ⟪normalChainStress (g false) (Y (X x)) -
    normalChainStress (g true) (Y (X x)), ν⟫_ℝ = _
  rw [inner_sub_left, hSym, hSym, ← inner_sub_left, hSplit false, hSplit true,
    normal_chain_stress_interface_jump G ν hνNorm hG, real_inner_smul_left]
  change (t true-t false) * ⟪G, Y (X x)⟫_ℝ = -b (X x) * ⟪G, Y (X x)⟫_ℝ
  rw [hJump]
  ring

end YauGap.Spectral
