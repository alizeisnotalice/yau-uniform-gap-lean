module
public import YauGap.Rotation.ExponentialSphereHausdorff
public import YauGap.Hodge.LaplaceRange
public import YauGap.Spectral.BesselTraceMollifierEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral
open scoped Topology ContDiff InnerProductSpace ENNReal Convolution
namespace YauGap.Rotation

variable {n:ℕ}
local notation "F" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Scalar spherical Green pairing for two smooth ambient representatives. -/
theorem sphereScalarIBP_smooth {f φ:F→ℝ} (hf:ContDiff ℝ ∞ f) (hφ:ContDiff ℝ ∞ φ):
    (∫ q:S,f q * roundLaplacian φ q ∂sphericalProbability F)+
      (∫ q:S,fderiv ℝ f q (roundGradient φ q) ∂sphericalProbability F)=0:=by
  have hW : ContDiff ℝ ∞ (roundGradient φ):=
    contDiff_iff_contDiffAt.mpr fun _=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
  have hFW : ContDiff ℝ ∞ (fun q=>f q • roundGradient φ q):=hf.smul hW
  have ht (q:F) (hq:‖q‖=1):⟪q,roundGradient φ q⟫_ℝ=0:=inner_sphereProjectedGradient_position hq
  have hTan (q:F) (hq:‖q‖=1):⟪q,f q • roundGradient φ q⟫_ℝ=0:=by
    simp [real_inner_smul_right,ht q hq]
  have hSt:=integral_sphereDivergence_eq_zero hFW hTan
  let μ:=sphericalProbability F
  have hZ : Continuous (sphereDivergence (fun q=>f q • roundGradient φ q)):=by
    exact continuous_iff_continuousAt.mpr fun q=>continuousAt_sphereDivergence_of_contDiffAt
      (hFW.contDiffAt.of_le (by simp))
  have hInt:(∫ q:S,sphereDivergence (fun q=>f q • roundGradient φ q) q ∂μ)=0:=by
    rw [show μ=sphericalProbability F from rfl,integral_roundProbability_ambient _ hZ.measurable]
    change (((roundVolume n).real univ)⁻¹)*
      (∫ q in unitSphere n,sphereDivergence (fun q=>f q • roundGradient φ q) q ∂μHE[n+1])=0
    rw [show unitSphere n=sphere (0:F) 1 by ext q;simp [unitSphere]]
    rw [hSt,mul_zero]
  let A (q:S):ℝ:=f q*roundLaplacian φ q
  let B (q:S):ℝ:=fderiv ℝ f q (roundGradient φ q)
  have he:∀ q:S,sphereDivergence (fun q=>f q • roundGradient φ q) q=A q+B q:=by
    intro q
    exact sphereDivergence_smul (hW.differentiable (by simp) q)
      (hf.differentiable (by simp) q) ((real_inner_comm _ _).trans
      (ht q (mem_sphere_zero_iff_norm.mp q.property)))
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hA:Continuous A:=(hf.continuous.comp continuous_subtypeVal).mul
    ((continuous_roundLaplacian hφ).comp continuous_subtypeVal)
  have hB:Continuous B:=((hf.continuous_fderiv (by simp)).comp continuous_subtypeVal).clm_apply
    (hW.continuous.comp continuous_subtypeVal)
  rw [integral_congr_ae (ae_of_all μ he),integral_add (hA.integrable_of_hasCompactSupport isClosed_closure.isCompact)
    (hB.integrable_of_hasCompactSupport isClosed_closure.isCompact)] at hInt
  exact hInt

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Exact uniform bound for the normalized, nonnegative true mollifier, at
every ambient point and every integer scale. -/
theorem greenMollifier_norm_le (f:F→V) {C:ℝ} (hf:∀x,‖f x‖≤C) (j:ℕ) (x:F):
    ‖besselTraceMollify volume f j x‖≤C:=by
  let φ:=besselTraceApproxBump (E:=F) j
  have H:∀ᵐ y ∂(volume:Measure F),
      ‖(ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume y) (f (x-y))‖≤φ.normed volume y*C:=by
    refine ae_of_all _ fun y=>?_
    rw [ContinuousLinearMap.lsmul_apply,norm_smul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) y)]
    exact mul_le_mul_of_nonneg_left (hf _) (φ.nonneg_normed (μ:=volume) y)
  rw [besselTraceMollify,convolution_def]
  have H':=norm_integral_le_of_norm_le ((φ.integrable_normed (μ:=volume)).mul_const C) H
  simpa only [integral_mul_const,φ.integral_normed,one_mul] using H'

end YauGap.Rotation
