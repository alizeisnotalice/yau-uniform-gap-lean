module
public import YauGap.Rotation.IncrementWeakExteriorCanonical
public import YauGap.Limit.ActualIncrementDivergenceCanonical

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem increment_normalized_volume_pair {A B:Type*}
    [NormedAddCommGroup A][InnerProductSpace ℝ A][NormedAddCommGroup B][InnerProductSpace ℝ B]
    (L:A→L[ℝ]B)(u:Lp A 2 (sphereVolume n)){g:V→B}(hg:MemLp g 2 (sphereVolume n)):
    (∫x:S,⟪L (normalizedVolumeL2 u x),g x⟫_ℝ∂ρ)=
      ((roundVolume n).real univ)⁻¹*incrementMappedPair L u hg:=by
  rw [incrementMappedPair_eq]
  have hI:Integrable (fun q=>⟪L (u q),g q⟫_ℝ) (sphereVolume n):=incrementL2_mapped_integrable L u hg
  calc
    _=∫x:S,⟪L (u x),g x⟫_ℝ∂ρ:=by
      apply integral_congr_ae
      filter_upwards [normalizedVolumeL2_ae u] with x hx
      rw [hx]
    _=_:=integral_sphericalProbability_ambient_ae _ hI.aestronglyMeasurable

theorem increment_normalized_surface_pair (hM:Hypersurface M){A B:Type*}
    [NormedAddCommGroup A][InnerProductSpace ℝ A][NormedAddCommGroup B][InnerProductSpace ℝ B]
    (L:A→L[ℝ]B)(u:Lp A 2 (surfaceMeasure M)){g:V→B}(hg:MemLp g 2 (surfaceMeasure M)):
    (∫x:S,⟪L (normalizedSurfaceL2 hM u x),g x⟫_ℝ∂sphericalSurfaceMeasure M)=
      ((roundVolume n).real univ)⁻¹*incrementMappedPair L u hg:=by
  rw [incrementMappedPair_eq]
  have hI:Integrable (fun q=>⟪L (u q),g q⟫_ℝ) (surfaceMeasure M):=incrementL2_mapped_integrable L u hg
  calc
    _=∫x:S,⟪L (u x),g x⟫_ℝ∂sphericalSurfaceMeasure M:=by
      apply integral_congr_ae
      filter_upwards [normalizedSurfaceL2_ae hM u] with x hx
      rw [hx]
    _=_:=integral_sphericalSurfaceMeasure_ae hM _ hI.aestronglyMeasurable

/-- Actual normalized weak curl pairing in the same physical measures as
the scalar inverse and the actual canonical weak divergence. -/
theorem incrementExterior_canonical_normalized
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {G F ξ:V→ℝ}(hG:ContDiff ℝ ∞ G)(hF:ContDiff ℝ ∞ F)(hξ:ContDiff ℝ ∞ ξ)
    (hMult:EqOn G (fun q=>ξ q*F q) M)
    {X Y:V→V}(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    let pg:=actualCanonicalPN hM G hG
    let pf:=actualCanonicalPN hM F hF
    let Tg:=actualCanonicalTensorN hM hc hn G hG
    let Tf:=actualCanonicalTensorN hM hc hn F hF
    let A:=incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) X Y
    let C:=incrementExteriorTestDiv X Y
    let B:=incrementWedgeTest ξ X Y
    let Q:=incrementSurfaceWedgeTest M c e X Y
    (∫x:S,⟪pg x,A x⟫_ℝ∂ρ)+(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tg x),C x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),-ξ x • C x-B x⟫_ℝ∂ρ)=
      (∫x:S,⟪physicalSurfaceGradient M G x,Q x⟫_ℝ∂sphericalSurfaceMeasure M)+
      (∫x:S,⟪physicalSurfaceGradient M F x,-ξ x • Q x⟫_ℝ∂sphericalSurfaceMeasure M):=by
  obtain ⟨N,hN,_,hNTrace⟩:=exists_smooth_tangent_outwardSphereNormal hM hc
  let D:=incrementExteriorTests hM hc hξ hN hX hY e
  let pg:=sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM G hG.continuous))
  let pf:=sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM F hF.continuous))
  let Tg:=actualCanonicalPoissonT hM hc hn G hG
  let Tf:=actualCanonicalPoissonT hM hc hn F hF
  let Jg:=surfaceGradientL2 hM G (hG.of_le (by simp))
  let Jf:=surfaceGradientL2 hM F (hF.of_le (by simp))
  have hGJ:(∫x:S,⟪physicalSurfaceGradient M G x,D.Gj x⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫x:S,⟪normalizedSurfaceL2 hM Jg x,D.Gj x⟫_ℝ∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [actualCanonicalJN_ae hM G hG] with x hx
    change normalizedSurfaceL2 hM Jg x=physicalSurfaceGradient M G x at hx
    rw [hx]
  have hFJ:(∫x:S,⟪physicalSurfaceGradient M F x,D.Fj x⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫x:S,⟪normalizedSurfaceL2 hM Jf x,D.Fj x⟫_ℝ∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [actualCanonicalJN_ae hM F hF] with x hx
    change normalizedSurfaceL2 hM Jf x=physicalSurfaceGradient M F x at hx
    rw [hx]
  change (∫x:S,⟪(ContinuousLinearMap.id ℝ V) (normalizedVolumeL2 pg x),D.Gp x⟫_ℝ∂ρ)+
    (∫x:S,⟪(ContinuousLinearMap.id ℝ V) (normalizedVolumeL2 pf x),D.Fp x⟫_ℝ∂ρ)+
    (∫x:S,⟪actualTensorColumnCLM e (normalizedVolumeL2 Tg x),D.Gt x⟫_ℝ∂ρ)+
    (∫x:S,⟪actualTensorColumnCLM e (normalizedVolumeL2 Tf x),D.Ft x⟫_ℝ∂ρ)=
    (∫x:S,⟪physicalSurfaceGradient M G x,D.Gj x⟫_ℝ∂sphericalSurfaceMeasure M)+
    (∫x:S,⟪physicalSurfaceGradient M F x,D.Fj x⟫_ℝ∂sphericalSurfaceMeasure M)
  rw [increment_normalized_volume_pair _ _ D.hGp,increment_normalized_volume_pair _ _ D.hFp,
    increment_normalized_volume_pair _ _ D.hGt,increment_normalized_volume_pair _ _ D.hFt,hGJ,hFJ]
  change _=(∫x:S,⟪(ContinuousLinearMap.id ℝ V) (normalizedSurfaceL2 hM Jg x),D.Gj x⟫_ℝ∂sphericalSurfaceMeasure M)+
      (∫x:S,⟪(ContinuousLinearMap.id ℝ V) (normalizedSurfaceL2 hM Jf x),D.Fj x⟫_ℝ∂sphericalSurfaceMeasure M)
  rw [increment_normalized_surface_pair hM _ _ D.hGj,increment_normalized_surface_pair hM _ _ D.hFj]
  simp only [←mul_add]
  congr 1
  exact incrementExterior_canonical_pair hM hc hn hG hF hξ hMult hN hNTrace hX hY e

end YauGap.Rotation
