module
public import YauGap.Rotation.SurfaceDivergenceTraceWeak

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The on-surface differentiated compact Green receiver belongs to
the genuine physical scalar/vector L² spaces. Fixed-surface domination
is used only to establish these spaces, not in uniform estimates. -/
theorem compactTrace_memLp {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ x∈M,∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    MemLp (wedgeActualPotential M weight t k G) 2 (surfaceMeasure M) ∧
      MemLp (surfaceKernelTraceGradient M c weight t k G) 2 (surfaceMeasure M):=by
  let μ:=surfaceMeasure M
  let U:=wedgeActualPotential M weight t k G
  let L:=surfaceKernelTraceGradient M c weight t k G
  let F:=surfaceRegularizedPotential M weight t k G
  let H(j:ℕ):V→V:=surfaceGradient M (F j)
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hMems:∀ᵐ y∂μ,y∈M:=ae_restrict_mem hM.1.measurableSet
  have hF(j:ℕ):ContDiff ℝ 1 (F j):=surfaceRegularizedPotential_contDiff hM hw ht htπ hI hG j
  have hH(j:ℕ):ContinuousOn (H j) M:=continuousOn_surfaceGradient hM.2.2.2.1 (hF j)
  have hU(y:V)(hy:y∈M):Tendsto (fun j=>F j y) atTop (𝓝 (U y)):=
    surfaceRegularizedPotential_pointwise hM hn hw ht htπ hD hκ hI hK
      (hM.2.2.1 y hy) hG hP (fun z hz hzP=>(hSupport z hz hzP).1) (hRow y hy)
  have hL(y:V)(hy:y∈M):Tendsto (fun j=>H j y) atTop (𝓝 (L y)):=
    surfaceKernelTraceGradient_pointwise hM hn hc hw ht htπ hD hE hκ hI hK hKd hy hG hP hSupport (hRow y hy)
  have hUm:AEStronglyMeasurable U μ:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun j=>(hF j).continuous.aestronglyMeasurable) (hMems.mono fun y hy=>hU y hy)
  have hLm:AEStronglyMeasurable L μ:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun j=>(hH j).aestronglyMeasurable hM.1.measurableSet) (hMems.mono fun y hy=>hL y hy)
  obtain ⟨B,hB,hbound⟩:=surfaceRegularizedPotential_uniform_bound hM hn hc hw ht htπ hD hE hκ hI hK hKd hG hP hSupport hRow
  have hUbd(y:V)(hy:y∈M):‖U y‖≤B:=le_of_tendsto (hU y hy).norm (Eventually.of_forall fun j=>(hbound j y hy).1)
  have hLbd(y:V)(hy:y∈M):‖L y‖≤B:=le_of_tendsto (hL y hy).norm (Eventually.of_forall fun j=>(hbound j y hy).2)
  exact ⟨MemLp.of_bound hUm B (hMems.mono hUbd),MemLp.of_bound hLm B (hMems.mono hLbd)⟩

end YauGap.Rotation
