module
public import YauGap.Rotation.ExponentialCompactTraceIBP
public import YauGap.Rotation.ExponentialCompactTraceLp

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 1500000

/-- Direct actual smooth charge integration by parts for the original
localized potential; the surface gradient is the genuine signed
regularized trace limit. The same normalizer W occurs twice, once
in the potential and once in the normalized surface measure. -/
theorem compactTrace_gradient_normalized {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G L:V→ℝ}(hG:ContDiff ℝ ∞ G)(hL:ContDiff ℝ ∞ L)
    (hΔ:YauGap.Green.IsLaplacian M G L)
    (hP:MeasurableSet P)(hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ x∈M,∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    let U:=wedgeActualPotential M weight t k G
    let H:=surfaceKernelTraceGradient M c weight t k G;
    (-(∫x:S,L x*(-(W⁻¹*U x))∂sphericalSurfaceMeasure M))=
      (-(W⁻¹)^2)*(∫y,⟪surfaceGradient M G y,H y⟫_ℝ∂surfaceMeasure M) := by
  dsimp only
  let U:=wedgeActualPotential M weight t k G
  let H:=surfaceKernelTraceGradient M c weight t k G
  obtain ⟨hUm,hHm⟩:=compactTrace_memLp hM hn hc hw ht htπ hD hE hκ hI hK hKd
    (hG.of_le (by simp)) hP hSupport hRow
  obtain ⟨_,_,hPair⟩:=surfaceKernelTraceGradient_weak hM hn hc hw ht htπ hD hE hκ hI hK hKd
    (hG.of_le (by simp)) hP hSupport hRow
  have hPaireq:=compactTrace_pair_of_coordinate hM hG hΔ hHm hUm (fun b hb v=>hPair b (hb.of_le (by simp)) v)
  have hF:AEStronglyMeasurable (fun y:V=>L y*(-(W⁻¹*U y))) (surfaceMeasure M):=
    hL.continuous.aestronglyMeasurable.mul (hUm.aestronglyMeasurable.const_mul W⁻¹).neg
  rw [integral_sphericalSurfaceMeasure_ae hM _ hF,hPaireq]
  have he:(fun y:V=>L y*(-(W⁻¹*U y)))=fun y=>-W⁻¹*(L y*U y):=by funext y;ring
  rw [he,integral_const_mul]
  ring

end YauGap.Rotation
