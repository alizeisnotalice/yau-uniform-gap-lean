module
public import YauGap.Limit.ActualCompactLipPhysicalScale
public import YauGap.Rotation.AngularScaleGeometrySupremum

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ

/-- The actual physical source on the sphere subtype: its pushforward
is κ times the unnormalized area measure, not the probability measure. -/
def actualPhysicalAngularSource (M:Set V)(κ:ℝ):Measure S:=
  ENNReal.ofReal (κ*W) • sphericalSurfaceMeasure M

theorem actualPhysicalAngularSource_map (hM:Hypersurface M){κ:ℝ}(hκ:0≤κ):
    Measure.map (Subtype.val:S→V) (actualPhysicalAngularSource M κ)=ENNReal.ofReal κ • surfaceMeasure M:=by
  unfold actualPhysicalAngularSource
  rw [Measure.map_smul _ measurable_subtypeVal.aemeasurable, sphericalSurfaceMeasure_map hM,smul_smul]
  have hW:0<W:=roundVolume_mass_pos n
  have hWtop:roundVolume n univ≠⊤:=measure_ne_top _ _
  rw [ENNReal.ofReal_mul hκ]
  change (ENNReal.ofReal κ * ENNReal.ofReal ((roundVolume n univ).toReal) *
    (roundVolume n univ)⁻¹) • surfaceMeasure M=_
  rw [ENNReal.ofReal_toReal hWtop,mul_assoc,ENNReal.mul_inv_cancel (by
    intro h; simp [h,Measure.real] at hW) hWtop,mul_one]

/-- The physical angular density is the actual probability kernel
divided by W. This is an equality of genuine integrals on the same
Haar law, not a new angular comparison. -/
theorem actualPhysicalAngularIntegral_scale (hM:Hypersurface M)
    {a:S}{w:V}{μ:Measure G}{ν:Measure (orthogonalStabilizer (a:V))}
    [IsProbabilityMeasure ν] {t κ:ℝ}(hκ:0≤κ)(b:V→ℝ):
    W⁻¹*angularScaleSharpIntegral μ ν w t (actualPhysicalAngularSource M κ)
      (fun x:S=>b x) (physicalSurfaceNormal M c)=
    κ^2*W*angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure M)
      (fun x:S=>b x) (physicalSurfaceNormal M c):=by
  let m:=sphericalSurfaceMeasure M
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  have hW:0<W:=roundVolume_mass_pos n
  unfold actualPhysicalAngularSource angularScaleSharpIntegral
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_smul_left,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hκ hW.le)]
  field_simp
  <;> ring

/-- The original physical angular compact identity with signed U,
including the genuine source measure and exact room for the error.
The energy is the normalized tensor increment multiplied by κ²W. -/
theorem actualSignedCompact_angular
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {b:V→ℝ}{K:ℝ≥0}(hb:LipschitzOnWith K b (unitSphere n))
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C κ:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(htsmall:t≤1/2)(hC:0≤C)(hκ:0≤κ)
    [IsProbabilityMeasure (shortHaarProbability μ t)]:
    let wgt:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let U:=actualSignedCompactPotential M κ wgt t k b
    let L:=actualSignedCompactTrace M c κ wgt t k b
    let μM:=ENNReal.ofReal κ • surfaceMeasure M
    let T:=actualPoissonH1TN hM hc (by omega : 0<n) (actualLipschitzGraph hM hc b hb)
    ∃ ε:ℝ, |ε|≤(n:ℝ)*C*t^2/W*(∫x,|b x|∂μM)^2∧
      W⁻¹*angularScaleSharpIntegral μ ν w t (actualPhysicalAngularSource M κ)
        (fun x:S=>b x) (physicalSurfaceNormal M c)=
      (1/2:ℝ)*(κ^2*W*incrementTensorEnergy (shortHaarProbability μ t) T)+
      2*(∫x,⟪intrinsicTraceGradient M b x,L x⟫_ℝ∂μM)-
      (n:ℝ)*(∫x,b x*U x∂μM)+ε:=by
  dsimp only
  obtain ⟨ε,hε,he⟩:=actualCompactLip_angular_identity hM hc hn hb hw haw B ht htsmall hC
  have hW:0<W:=roundVolume_mass_pos n
  have hS:0≤κ^2*W:=mul_nonneg (sq_nonneg κ) hW.le
  refine ⟨κ^2*W*ε,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hS]
    apply (mul_le_mul_of_nonneg_left hε hS).trans
    simp only [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hκ]
    apply le_of_eq
    field_simp
    <;> ring
  · rw [actualPhysicalAngularIntegral_scale hM hκ]
    unfold actualSignedCompactPotential actualSignedCompactTrace
    simp only [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hκ]
    simp_rw [real_inner_smul_right, integral_const_mul]
    have hUI:(∫x,b x*(-(κ/W)*wedgeActualPotential M (sphericalRadialAreaRatio V n) t
        (shortHaarKernel μ ν w t) b x)∂surfaceMeasure M)=
      -(κ/W)*(∫x,b x*wedgeActualPotential M (sphericalRadialAreaRatio V n) t
        (shortHaarKernel μ ν w t) b x∂surfaceMeasure M):=by
      simp_rw [←mul_assoc, mul_comm _ (-(κ/W)), mul_assoc, integral_const_mul]
    rw [hUI,he]
    field_simp
    <;> ring

end YauGap.Limit
