module
public import YauGap.Limit.ActualCompactLipHaarLimit
public import YauGap.Limit.ActualPoissonLipProduct
public import YauGap.Hodge.ActualProductTestReplacementChain
public import YauGap.Normalization.MaskEnergy

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "vol" => sphereVolume n

/-- True first surface derivative of the actual charge χ Φ(f),
obtained without identifying sphere-volume a.e. and wall a.e. -/
theorem actualSampling_surface_profile_gradient (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {χ f:V→ℝ}{K:ℝ≥0}(hχ:LipschitzOnWith K χ (unitSphere n))
    (hf:ContDiff ℝ ∞ f){φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    ∀ᵐ x∂surfaceMeasure M,intrinsicTraceGradient M (fun y=>χ y*φ (f y)) x=
      (χ x*deriv φ (f x))•surfaceGradient M f x+φ (f x)•intrinsicTraceGradient M χ x:=by
  obtain ⟨L,hL⟩:=actualProduct_smooth_sphere_lip ((hφ.comp hf).of_le (by simp))
  obtain ⟨D,hD⟩:=actualProduct_mul_sphere_lip hχ hL
  have h:=actualLipschitzGraph_product hM hc hL hχ hD
  filter_upwards [h,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx hxM
  change intrinsicTraceGradient M (fun y=>χ y*(φ∘f) y) x=_
  rw [hx]
  change χ x • intrinsicTraceGradient M (φ∘f) x+φ (f x)•intrinsicTraceGradient M χ x=_
  rw [actualSpatial_intrinsic_smooth_eq hM (hφ.comp hf) hxM]
  rw [surfaceGradient_scalar_comp (hf.differentiable (by simp) x)
    ((hφ.differentiable (by simp) (f x)).hasDerivAt),smul_smul]

/-- The actual radial gradient of the glued chamber representative
is the literal chamber-gradient field, on either open side. -/
theorem actualSampling_chamber_radial_gradient (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {j:V→ℝ}{hj:ContDiff ℝ ∞ j}(A:ActualChamberExtension hM hc j hj):
    ∀ᵐ x∂vol,gradient (radialExtension A.value) x=
      glueSphereRegions M c (roundGradient∘A.chambers) x:=by
  have hS:∀ᵐ x∂vol,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hO:∀ᵐ x∂vol,x∉M:=by
    exact ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using sphereVolume_interface_null hM)
  filter_upwards [hS,hO] with x hx hxm
  have hx0:x≠0:=by intro he;rw [he] at hx;norm_num at hx
  have hR:x∈region M c false∪region M c true:=by
    rw [region_union]
    exact ⟨mem_sphere_zero_iff_norm.mpr hx,hxm⟩
  have hOne(s:Bool)(hs:x∈region M c s):gradient (radialExtension A.value) x=
      glueSphereRegions M c (roundGradient∘A.chambers) x:=by
    obtain ⟨O,hOpen,hOeq⟩:=hc.region_open hM s
    have hxO:x∈O:=(show x∈Round n∩O from hOeq ▸ hs).2
    have hC:ContinuousAt (radialRetraction:V→V) x:=
      (contDiffAt_radialRetraction (k:=1) hx0).continuousAt
    have hT:Tendsto (radialRetraction:V→V) (𝓝 x) (𝓝 x):=by
      have hh:=hC.tendsto
      rwa [radialRetraction_eq_self_of_norm_eq_one hx] at hh
    have he:radialExtension A.value =ᶠ[𝓝 x] radialExtension (A.chambers s):=by
      filter_upwards [hT.eventually (hOpen.mem_nhds hxO),isOpen_compl_singleton.mem_nhds hx0] with y hy hy0
      have hys:radialRetraction y∈region M c s:=hOeq.symm ▸
        ⟨mem_sphere_zero_iff_norm.mpr (norm_radialRetraction hy0),hy⟩
      exact eqOn_glueSphereRegions A.chambers s hys
    unfold gradient
    rw [he.fderiv_eq]
    change gradient (radialExtension (A.chambers s)) x=_
    rw [gradient_radialExtension_eq_sphereProjectedGradient hx ((A.smooth s).differentiable (by simp) x),
      eqOn_glueSphereRegions (roundGradient∘A.chambers) s hs]
    rfl
  exact hR.elim (hOne false) (hOne true)

/-- Actual volume derivative of χ Φ(w), with the same shared
chamber value w and its real radial derivative. -/
theorem actualSampling_volume_profile_gradient (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {χ j:V→ℝ}{K:ℝ≥0}(hχ:LipschitzOnWith K χ (unitSphere n))
    {hj:ContDiff ℝ ∞ j}(A:ActualChamberExtension hM hc j hj)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    ∀ᵐ x∂vol,gradient (radialExtension (fun y=>χ y*φ (A.value y))) x=
      (χ x*deriv φ (A.value x))•glueSphereRegions M c (roundGradient∘A.chambers) x+
        φ (A.value x)•gradient (radialExtension χ) x:=by
  obtain ⟨L,hL⟩:=actualProduct_chamber_sphere_lip A
  have hS:∀ᵐ x∂vol,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  filter_upwards [hS,actualProduct_sphereLip_radial_diff hχ,actualProduct_sphereLip_radial_diff hL,
    actualSampling_chamber_radial_gradient hM hc A] with x hx hDx hDw hGw
  have hP:DifferentiableAt ℝ (radialExtension (φ∘A.value)) x:=
    (hφ.differentiable (by simp) _).comp x hDw
  change gradient (radialExtension (fun y=>χ y*(φ∘A.value) y)) x=_
  rw [actualProduct_radial_mul hx hDx hP]
  have he:gradient (radialExtension (φ∘A.value)) x=
      deriv φ (A.value x)•gradient (radialExtension A.value) x:=by
    unfold gradient
    change (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ (φ∘radialExtension A.value) x)=_
    rw [((hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hDw.hasFDerivAt).fderiv,
      map_smul,radialExtension_eq_on_unit _ hx]
  rw [he,hGw,smul_smul]
  rfl

end YauGap.Limit
