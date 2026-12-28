module
public import YauGap.Rotation.ProfileTangentialDualNormalList

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- The projected-normal Green part for the entire finite profile
vector, on the same weighted physical patch, with no multiplicity loss. -/
theorem profileNormalList_weighted_bound (hn:2≤n):
    ∃ δ D:ℝ,0<δ∧0<D∧∀ {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (a:S)(w:V),‖w‖=1→⟪(a:V),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:V))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A:S→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
    ∀ {t κ weight C L:ℝ},0<t→t<δ→t≤Real.pi/2→0≤κ→0<weight→0≤C→0≤L→
    (∀s,0<s→s≤t→MeasurableSet (shortRotationBall V s))→
    ∀ (k:ℝ→ℝ),
    IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)→
    (∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)→
    (∀y s,0<s→s≤t→angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A (ball y s)≤ENNReal.ofReal (κ*s^n))→
    ∀ B:ℝ≥0∞,(∀s,0<s→s≤t→ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure M) A
      (physicalSurfaceNormal M c))≤B)→
    ∀{ι:Type}(J:Finset ι)(G:ι→S→ℝ),
    let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A
    (∀ᵐ x∂η,(∑m∈J,(G m x)^2)≤L^2)→
    (∫⁻ y,ENNReal.ofReal (∑m∈J,‖∫x,G m x•surfaceKernelNormalLimit M c weight t k y.val x.val∂η‖^2)∂η)≤
      ENNReal.ofReal (D*L^2*C^2*κ*t)*B:=by
  obtain ⟨δ,D,hδ,hD,hP⟩:=angularScale_projection_bound n hn
  refine ⟨δ,D,hδ,hD,?_⟩
  intro M hM c hc a w hw haw μ _ _ ν _ _ A hA hAb t κ weight C L ht htδ htπ hκ hwgt hC hL hBall k hI hDer hGrowth B hB ι J G η hList
  let m:=sphericalSurfaceMeasure M
  haveI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  have hLe:η≤m:=angularScaleWeightedMeasure_le m A (fun x=>(hAb x).2)
  haveI:IsFiniteMeasure η:=isFiniteMeasure_of_le _ hLe
  have hSupp:∀ᵐ y:S∂η,(y:V)∈M:=ae_mono hLe (sphericalSurfaceMeasure_ae hM)
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have hT:=physicalSurfaceNormal_tangent_ae hM hc
  have hP':=hP a w hw haw (μ:=μ) (ν:=ν) m A (physicalSurfaceNormal M c) hA hNm hAb hNu hT
    ht htδ hκ hBall hGrowth B hB
  let P:=angularScaleProjectionPotential η (physicalSurfaceNormal M c) t
  have hPm:Measurable P:=angularScaleProjectionPotential_measurable η _ hNm t
  have hp:∀ᵐ y∂η,ENNReal.ofReal (∑m∈J,‖∫x,G m x•surfaceKernelNormalLimit M c weight t k y.val x.val∂η‖^2)≤
      (ENNReal.ofReal L)^2*(ENNReal.ofReal C)^2*(P y)^2:=by
    filter_upwards [hSupp] with y hy
    have hh:=profileVectorList_lintegral η J (fun x=>surfaceKernelNormalLimit M c weight t k y.val x.val) G hL hList
    have hK:(∫⁻ x,ENNReal.ofReal ‖surfaceKernelNormalLimit M c weight t k y.val x.val‖∂η)≤ENNReal.ofReal C*P y:=by
      unfold P angularScaleProjectionPotential
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hSupp] with x hx
      exact (angularScale_normal_kernel_point hM hc hwgt ht htπ hC hI hDer y x hy hx).trans_eq (by ring)
    refine hh.trans ?_
    rw [←mul_pow,←mul_pow]
    exact (pow_le_pow_left₀ zero_le (mul_le_mul' (le_rfl : ENNReal.ofReal L≤ENNReal.ofReal L) hK) 2).trans_eq (by rw [←mul_assoc,mul_pow])
  calc
    _≤∫⁻ y,(ENNReal.ofReal L)^2*(ENNReal.ofReal C)^2*(P y)^2∂η:=lintegral_mono_ae hp
    _=(ENNReal.ofReal L)^2*(ENNReal.ofReal C)^2*(∫⁻ y,(P y)^2∂η):=lintegral_const_mul _ (hPm.pow_const 2)
    _≤(ENNReal.ofReal L)^2*(ENNReal.ofReal C)^2*(ENNReal.ofReal (D*κ*t)*B):=mul_le_mul' le_rfl hP'
    _=_:=by
      rw [←ENNReal.ofReal_pow hL,←ENNReal.ofReal_pow hC,←ENNReal.ofReal_mul (sq_nonneg L),←mul_assoc,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 2 <;> ring
end YauGap.Rotation
