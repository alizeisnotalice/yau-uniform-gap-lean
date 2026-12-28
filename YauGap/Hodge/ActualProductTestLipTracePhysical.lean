module
public import YauGap.Hodge.ActualProductTestLipTraceData
public import YauGap.Hodge.ActualProductTestMainPairLiteral

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The genuine weak trace derivative depends only on the restriction
of the source to M, including its actual intrinsic derivative. -/
theorem actualProduct_lip_trace_congr_source {M:Set V}(hM:Hypersurface M)
    (c:Round n→Bool)(weight t:ℝ)(k:ℝ→ℝ){G H:V→ℝ}(h:EqOn G H M):
    actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G)=
      actualCompactLipTrace M c weight t k H (intrinsicTraceGradient M H):=by
  have hD:=intrinsicTraceGradient_congr_on hM h
  funext x
  unfold actualCompactLipTrace actualCompactLipTangent
  have hT:(∑i:Fin (n+2),(∫y,wedgeActualGreen weight t k x y*
      actualCompactLipRemainder M x (coordinateVector i) G (intrinsicTraceGradient M G) y∂surfaceMeasure M)•coordinateVector i)=
    ∑i:Fin (n+2),(∫y,wedgeActualGreen weight t k x y*
      actualCompactLipRemainder M x (coordinateVector i) H (intrinsicTraceGradient M H) y∂surfaceMeasure M)•coordinateVector i:=by
    apply sum_congr rfl
    intro i _
    congr 1
    apply integral_congr_ae
    filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    simp only[actualCompactLipRemainder,h hy,hD]
  rw[hT]
  congr 1
  apply integral_congr_ae
  filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  rw[h hy]

/-- Actual common smooth approximation of the literal compact
sphere-Lipschitz charge, with both independent derivative limits,
and genuine radial differentiability a.e. in sphere volume. -/
theorem actualProduct_sphereLip_trace_data {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G:V→ℝ}{K:ℝ≥0}(hG:LipschitzOnWith K G (unitSphere n)):
    Nonempty (ActualProductTraceData M (wedgeActualPotential M weight t k G)
      (actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G)))∧
    (∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (wedgeActualPotential M weight t k G)) x):=by
  obtain ⟨g,hg,hEq⟩:=hG.extend_real
  have he:EqOn G g M:=fun x hx=>hEq (hM.2.2.1 x hx)
  rw[actualProduct_potential_congr_source hM weight t k he,actualProduct_lip_trace_congr_source hM c weight t k he]
  obtain ⟨P⟩:=actualProduct_scalar_data hM hc g hg
  exact ⟨actualProduct_lip_potential_trace_data hM hn hc hw ht htπ hD hE hI hK hKd hg.continuous P,
    actualProduct_potential_radial_diff hM hw ht htπ hI hg.continuous⟩

/-- Actual arbitrary real physical normalization of the same compact
potential (e.g. s=−κ/(σ W), e=0), preserving both physical gradients
and a.e. radial differentiability. -/
theorem actualProduct_sphereLip_affine_trace {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G:V→ℝ}{K:ℝ≥0}(hG:LipschitzOnWith K G (unitSphere n))(s e:ℝ):
    Nonempty (ActualProductTraceData M (fun x=>s*wedgeActualPotential M weight t k G x+e)
      (fun x=>s•actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G) x))∧
    (∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (fun x=>s*wedgeActualPotential M weight t k G x+e)) x):=by
  obtain ⟨⟨P⟩,hP⟩:=actualProduct_sphereLip_trace_data hM hn hc hw ht htπ hD hE hI hK hKd hG
  refine ⟨P.affine hM hP s e,?_⟩
  filter_upwards[hP] with x hx
  exact (hx.const_mul s).add_const e

end YauGap.Hodge
