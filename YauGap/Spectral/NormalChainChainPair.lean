module

public import YauGap.Spectral.NormalChainNormalizedPair
public import YauGap.Hodge.HessianNorm
public import YauGap.Hodge.StressNorm
public import YauGap.Sampling.LocalRadialStationarity

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge YauGap.Sampling

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (E (n+2))} {c : Separation.Round n → Bool}

theorem normal_chain_surface_gradient_scale (hM : Hypersurface M) (a : E (n+2) → ℝ)
    (ha : ContDiff ℝ ∞ a) (k : ℝ) (y : E (n+2)) :
    surfaceGradient M (fun z=>k*a z) y = k • surfaceGradient M a y := by
  rw [local_surfaceGradient_product M (fun _=>k) a y (differentiableAt_const _) (ha.differentiable (by simp) y)]
  have hZ : surfaceGradient M (fun _=>k) y=0 := by
    unfold surfaceGradient
    change surfaceTangent M y (gradient (Function.const (E (n+2)) k) y) = 0
    rw [gradient_const,map_zero]
  rw [hZ,smul_zero,add_zero]

/-- Literal finite chainpair identity, using separately smooth chamber
test fields and the *same* common trace for the multiplier on M.
There is no smoothness premise on the glued ambient function. -/
theorem normal_chain_physical_chainpair (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {r : ℝ} (hr : 0<r) {g q u v : testSpace hM}
    (P : NormalChainPhysicalPair hM hc r g q)
    (Q : NormalChainPhysicalPair hM hc r u v)
    (Y : E (n+2) → E (n+2)) (hY : ContDiff ℝ ∞ Y)
    (hYt : ∀ y,‖y‖=1→⟪y,Y y⟫_ℝ=0) :
    (∫ y,Q.a y*⟪surfaceGradient M P.b y,Y y⟫_ℝ ∂surfaceMeasure M) =
      (∫ y,glueSphereRegions M c (fun s z=>covariantTensorPair (gradient (P.f s))
        (fun p=>Q.f s p • Y p) z) y ∂sphereVolume n) +
      (n:ℝ)*(∫ y,Q.v y*⟪sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val y,Y y⟫_ℝ ∂sphereVolume n) := by
  let a₀ y := (Real.sqrt r)⁻¹*P.a y
  let b₀ y := Real.sqrt r*P.b y
  let Z (s : Bool) (y : E (n+2)) := Q.f s y • Y y
  have ha₀ : ContDiff ℝ ∞ a₀ := contDiff_const.mul P.ha
  have hb₀ : ContDiff ℝ ∞ b₀ := contDiff_const.mul P.hb
  have hZ : ∀ s y, y∈closure (Separation.region M c s)→ContDiffAt ℝ ∞ (Z s) y :=
    fun s y hy=>(Q.fSmooth s y hy).smul hY.contDiffAt
  have hZT : EqOn (Z false) (Z true) M := by
    intro y hy
    change Q.f false y • Y y=Q.f true y • Y y
    rw [Q.fTrace false hy,Q.fTrace true hy]
  have H := weak_regularHessian_gradientCharge hM hc (Y := Z) P.fSmooth
    (fun s _ _=>Eventually.of_forall (P.fEuler s)) P.fHarmonic ha₀ hb₀ P.fTrace P.fCharge hZ hZT
  change (∫ y,glueSphereRegions M c (fun s z=>covariantTensorPair (gradient (P.f s))
    (Z s) z + (n:ℝ)*⟪radialTangentField (gradient (P.f s)) z,radialTangentField (Z s) z⟫_ℝ) y
      ∂(μHE[n+1] : Measure (E (n+2))).restrict (sphere 0 1 \ M)) =
    ∫ y,⟪surfaceGradient M b₀ y,radialTangentField (Z false) y⟫_ℝ ∂surfaceMeasure M at H
  rw [sphereVolume_eq_twoSided hM] at H
  have hBdy : (∫ y,⟪surfaceGradient M b₀ y,radialTangentField (Z false) y⟫_ℝ ∂surfaceMeasure M) =
      ∫ y,Q.a y*⟪surfaceGradient M P.b y,Y y⟫_ℝ ∂surfaceMeasure M := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n] : Measure (E (n+2)))) hM.1.measurableSet] with y hy
    have hy₁ : ‖y‖=1 := hM.2.2.1 y hy
    have hZt : ⟪y,Z false y⟫_ℝ=0 := by
      change ⟪y,Q.f false y • Y y⟫_ℝ=0
      rw [real_inner_smul_right,hYt _ hy₁,mul_zero]
    change ⟪surfaceGradient M b₀ y,radialTangentField (Z false) y⟫_ℝ =
      Q.a y*⟪surfaceGradient M P.b y,Y y⟫_ℝ
    rw [radialTangentField_eq _ hy₁ hZt,normal_chain_surface_gradient_scale hM P.b P.hb]
    change ⟪Real.sqrt r • surfaceGradient M P.b y,Q.f false y • Y y⟫_ℝ=_
    rw [Q.fTrace false hy,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
      ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne',one_mul]
  let T s y := covariantTensorPair (gradient (P.f s)) (Z s) y
  let K s y := (n:ℝ)*⟪radialTangentField (gradient (P.f s)) y,radialTangentField (Z s) y⟫_ℝ
  have hSq (s : Bool) (y : E (n+2)) (hy : y∈closure (Separation.region M c s)) : ‖y‖=1 := by
    have h := closure_minimal ((Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hy
    simpa only [mem_sphere,dist_zero_right] using h
  have hSmooth (s : Bool) (y : E (n+2)) (hy : y∈closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (radialTangentField (gradient (P.f s))) y ∧ ContDiffAt ℝ ∞ (radialTangentField (Z s)) y := by
    have hy₁ := hSq s y hy
    have hy₀ : y≠0 := by intro h; simp [h] at hy₁
    constructor
    · apply contDiffAt_radialTangentField hy₀
      rw [radialRetraction_eq_self_of_norm_eq_one (hSq s y hy)]
      exact contDiffAt_sphereGradient_of_contDiffAt (P.fSmooth s y hy)
    · apply contDiffAt_radialTangentField hy₀
      rw [radialRetraction_eq_self_of_norm_eq_one (hSq s y hy)]
      exact hZ s y hy
  have hI₁ : Integrable (glueSphereRegions M c T) (sphereVolume n) := by
    apply normal_chain_integrable_glued hM hc
    intro s y hy
    obtain ⟨hF,hZ⟩:=hSmooth s y hy
    simp_rw [T,covariantTensorPair_eq_inner]
    exact ((continuousAt_covariantCoordinates_local hF).inner (continuousAt_covariantCoordinates_local hZ)).continuousWithinAt
  have hI₂ : Integrable (glueSphereRegions M c K) (sphereVolume n) := by
    apply normal_chain_integrable_glued hM hc
    intro s y hy
    obtain ⟨hF,hZ⟩ := hSmooth s y hy
    exact ((hF.continuousAt.inner hZ.continuousAt).const_mul _).continuousWithinAt
  change (∫ y,glueSphereRegions M c (fun s y=>T s y+K s y) y ∂sphereVolume n)=_ at H
  rw [normal_chain_glued_integral_add hM T K,integral_add hI₁ hI₂,hBdy] at H
  have hK : (∫ y,glueSphereRegions M c K y ∂sphereVolume n) =
      (n:ℝ)*(∫ y,Q.v y*⟪sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val y,Y y⟫_ℝ ∂sphereVolume n) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [normal_chain_ae_chamber (c := c) hM,P.gradientRep] with y hy hgrad
    have hO (s : Bool) (hys : y∈Separation.region M c s) : glueSphereRegions M c K y =
        (n:ℝ)*(Q.v y*⟪sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val y,Y y⟫_ℝ) := by
      have hy₁ := hSq s y (subset_closure hys)
      have hG₀ : ⟪y,gradient (P.f s) y⟫_ℝ=0 := by
        rw [real_inner_comm,inner_gradient_left,P.fEuler]
      have hZ₀ : ⟪y,Z s y⟫_ℝ=0 := by
        change ⟪y,Q.f s y • Y y⟫_ℝ=0
        rw [real_inner_smul_right,hYt _ hy₁,mul_zero]
      have hvEq : Q.v y = Q.f s y :=
        (Q.vChambers (show y∈unitSphere n from hy₁)).trans (eqOn_glueSphereRegions Q.f s hys)
      rw [eqOn_glueSphereRegions K s hys,hgrad,eqOn_glueSphereRegions _ s hys,hvEq]
      change (n:ℝ)*⟪radialTangentField (gradient (P.f s)) y,radialTangentField (Z s) y⟫_ℝ =
        (n:ℝ)*(Q.f s y*⟪gradient (P.f s) y,Y y⟫_ℝ)
      rw [radialTangentField_eq _ hy₁ hG₀,radialTangentField_eq _ hy₁ hZ₀]
      change _ = _
      rw [show Z s y=Q.f s y • Y y from rfl,real_inner_smul_right]
    exact hy.elim (hO false) (hO true)
  rw [hK] at H
  exact H.symm

end YauGap.Spectral
