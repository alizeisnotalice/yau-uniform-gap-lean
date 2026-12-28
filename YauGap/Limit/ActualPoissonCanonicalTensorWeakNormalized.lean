module
public import YauGap.Limit.ActualPoissonCanonicalTensorWeak

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Exact weak Hessian jump in the physical common sphere normalizer,
for the actual canonical compensated potential and arbitrary smooth
original source. -/
theorem actualCanonicalPoissonT_weak_normalized
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b){H:V→B}(hH:ContDiff ℝ ∞ H)
    (hTan:∀ q,‖q‖=1→∀ u,⟪q,H q u⟫_ℝ=0):
    (∫ x:S,⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (H x)⟫_ℝ∂sphericalSurfaceMeasure M)=
      (∫ x:S,⟪normalizedVolumeL2 (actualCanonicalPoissonT hM hc hn b hb) x,covariantCoordinates (H x)⟫_ℝ∂ρ)+
      ∫ x:S,⟪normalizedVolumeL2 (sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous))) x,
        poissonFullTensorDiv H x⟫_ℝ∂ρ:=by
  let T:=actualCanonicalPoissonT hM hc hn b hb
  let p:=sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous))
  let N(q:V):ℝ:=⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
  let D:=poissonFullTensorDiv H
  have hN:=actual_normalTensor_test_memLp hM hc hH
  have hD:MemLp D 2 (sphereVolume n):=sphere_memLp_of_continuousOn (fun q hq=>
    (poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt)
  have hL:(∫ x:S,⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (H x)⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫ x:S,b x*N x ∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    dsimp [N]
    unfold physicalSurfaceTensor physicalSurfaceNormal
    rw [if_pos hx,covariantCoordinates_charge_rankOne_pair]
  have hT:(∫ x:S,⟪normalizedVolumeL2 T x,covariantCoordinates (H x)⟫_ℝ∂ρ)=
      ∫ x:S,⟪T x,covariantCoordinates (H x)⟫_ℝ∂ρ:=by
    apply integral_congr_ae
    filter_upwards [normalizedVolumeL2_ae T] with x hx
    rw [hx]
  have hP:(∫ x:S,⟪normalizedVolumeL2 p x,D x⟫_ℝ∂ρ)=∫ x:S,⟪p x,D x⟫_ℝ∂ρ:=by
    apply integral_congr_ae
    filter_upwards [normalizedVolumeL2_ae p] with x hx
    rw [hx]
  rw [hL]
  change _=(∫x:S,⟪normalizedVolumeL2 T x,covariantCoordinates (H x)⟫_ℝ∂ρ)+
    ∫x:S,⟪normalizedVolumeL2 p x,D x⟫_ℝ∂ρ
  rw [hT,hP,integral_sphericalSurfaceMeasure_ae hM (fun q=>b q*N q)
    (hb.continuous.aestronglyMeasurable.mul hN.aestronglyMeasurable),
    integral_sphericalProbability_ambient_ae (fun x=>⟪T x,covariantCoordinates (H x)⟫_ℝ) ((Lp.aestronglyMeasurable T).inner
      (covariantCoordinates_continuous.comp hH.continuous).aestronglyMeasurable),
    integral_sphericalProbability_ambient_ae (fun x=>⟪p x,D x⟫_ℝ) ((Lp.aestronglyMeasurable p).inner hD.aestronglyMeasurable),
    ←mul_add]
  congr 1
  exact actualCanonicalPoissonT_weak hM hc hn hb hH hTan

end YauGap.Limit
