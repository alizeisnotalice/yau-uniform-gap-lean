module
public import YauGap.Hodge.ActualProductTestReplacementAlgebra
public import YauGap.Sampling.ActualSpatialCutoffFamilyEnergy
public import YauGap.Sampling.VolumeMinimalChord

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- True wall gradient of each profile-cutoff product. The cutoff
is merely Lipschitz on the sphere and equality on M, not equality of
ambient extensions, transfers the intrinsic derivative. -/
theorem actualProduct_profile_intrinsic_chain {M:Set V}(hM:Hypersurface M)
    {f χ:V→ℝ}{K:ℝ≥0}(hf:ContDiff ℝ ∞ f)
    (hχ:LipschitzOnWith K χ (unitSphere n))
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    ∀ᵐ x ∂surfaceMeasure M,
      intrinsicTraceGradient M (fun y=>χ y*deriv φ (f y)) x =
        deriv φ (f x)•intrinsicTraceGradient M χ x+
        (χ x*deriv (deriv φ) (f x))•surfaceGradient M f x:=by
  obtain ⟨g,hg,hEq⟩:=hχ.extend_real
  have he:EqOn χ g M:=fun x hx=>hEq (hM.2.2.1 x hx)
  have hd:ContDiff ℝ ∞ (deriv φ):=(contDiff_infty_iff_deriv.mp hφ).2
  have hdf:ContDiff ℝ ∞ (deriv φ∘f):=hd.comp hf
  have hMul:=actualSpatial_intrinsic_mul_ae hM hdf hg
  have hF:EqOn (fun y=>χ y*deriv φ (f y)) (fun y=>(deriv φ∘f) y*g y) M:=by
    intro x hx
    change χ x*deriv φ (f x)=deriv φ (f x)*g x
    rw[he hx]
    exact mul_comm _ _
  filter_upwards[hMul,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x h hx
  rw[intrinsicTraceGradient_congr_on hM hF]
  rw[h]
  rw[←intrinsicTraceGradient_congr_on hM he,actualSpatial_intrinsic_smooth_eq hM hdf hx,←he hx]
  rw[surfaceGradient_volume_comp_scalar (deriv φ) f x (hd.differentiable (by simp) (f x)) (hf.differentiable (by simp) x)]
  rw[smul_smul]
  rfl

/-- The actual common chamber value restricts to its smooth trace,
so its cutoff profile has the same intrinsic derivative as that trace. -/
theorem actualProduct_profile_chamber_intrinsic {M:Set V}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {j χ:V→ℝ}{K:ℝ≥0}(hj:ContDiff ℝ ∞ j)
    (A:ActualChamberExtension hM hc j hj)
    (hχ:LipschitzOnWith K χ (unitSphere n))
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    ∀ᵐ x∂surfaceMeasure M,intrinsicTraceGradient M (fun y=>χ y*deriv φ (A.value y)) x=
      deriv φ (j x)•intrinsicTraceGradient M χ x+
      (χ x*deriv (deriv φ) (j x))•surfaceGradient M j x:=by
  have he:EqOn (fun y=>χ y*deriv φ (A.value y)) (fun y=>χ y*deriv φ (j y)) M:=by
    intro x hx
    change χ x*deriv φ (A.value x)=χ x*deriv φ (j x)
    rw[A.eqOn_value hx]
  rw[intrinsicTraceGradient_congr_on hM he]
  exact actualProduct_profile_intrinsic_chain hM hj hχ hφ

end YauGap.Hodge
