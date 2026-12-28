module
public import YauGap.Rotation.ProfileTangentialDualLipTraceCombine

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Outside a genuine enlarged patch the literal trace derivative is
zero; both the signed tangential integration-by-parts kernel and the
projected normal kernel vanish beyond the compact angular radius. -/
theorem profileLipTraceGradient_zero_off_patch {M U O:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:ContinuousOn G M)(hU:MeasurableSet U)
    {D₀:ℝ}(hD₀:0≤D₀)(hdB:∀ᵐ y∂surfaceMeasure M,‖intrinsicTraceGradient M G y‖≤D₀)
    (hSupp:∀ᵐ y∂surfaceMeasure M,y∉U→G y=0∧intrinsicTraceGradient M G y=0)
    (hSep:∀x∈M,x∉O→∀y∈M,y∈U→t≤dist x y)
    (hRow:∀x∈M,∀s,0<s→s≤t→((surfaceMeasure M).restrict U) (ball x s)≤ENNReal.ofReal (κ*s^n))
    {x:V}(hx:x∈M)(hxO:x∉O):
    actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G) x=0:=by
  have hMe:∀ᵐ y∂(surfaceMeasure M).restrict U,y∈M∧y∈U:=by
    exact (ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)).and
      (ae_restrict_mem hU)
  have hAngle(y:V)(hy:y∈M)(hyU:y∈U):t≤Real.arccos ⟪x,y⟫_ℝ:=
    (hSep x hx hxO y hy hyU).trans (profileFar_chord_le_angle (hM.2.2.1 x hx) (hM.2.2.1 y hy))
  have hT:actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x=0:=by
    rw [actualCompactLipTangent_exact_signed hM hn hw ht htπ hD hκ hI hK x (hM.2.2.1 x hx) hG (intrinsicTraceGradient_measurable hM G) hD₀ hdB hU hSupp (hRow x hx)]
    have hE:∀ᵐ y∂(surfaceMeasure M).restrict U,wedgeActualGreen weight t k x y=0:=by
      filter_upwards [hMe] with y hy
      exact radialCompactGreen_outer n weight t k (hAngle y hy.1 hy.2)
    rw [show (∫y,wedgeActualGreen weight t k x y•(G y•profileTangentialZero M x y)∂(surfaceMeasure M).restrict U)=0 from by
      apply integral_eq_zero_of_ae
      filter_upwards [hE] with y hy;simp [hy],
      show (∫y,wedgeActualGreen weight t k x y•profileTangentialTransport x y (intrinsicTraceGradient M G y)∂(surfaceMeasure M).restrict U)=0 from by
        apply integral_eq_zero_of_ae
        filter_upwards [hE] with y hy;simp [hy]]
    simp
  have hN:(∫ y,G y•surfaceKernelNormalLimit M c weight t k x y∂surfaceMeasure M)=0:=by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet,hSupp] with y hy hSu
    by_cases hyU:y∈U
    · unfold surfaceKernelNormalLimit wedgeNormalCoefficient
      rw [wedge_radialGreen_derivative_outer n hw ht htπ hI (hAngle y hy hyU)]
      simp
    · simp [(hSu hyU).1]
  simp [actualCompactLipTrace,hT,hN]

end YauGap.Rotation
