module
public import YauGap.Rotation.IncrementWeakExteriorTests
public import YauGap.Limit.ActualIncrementDivergencePairing

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem incrementL2_mapped_integrable {Ω A B:Type*}[MeasurableSpace Ω]
    [NormedAddCommGroup A][InnerProductSpace ℝ A][NormedAddCommGroup B][InnerProductSpace ℝ B]
    {μ:Measure Ω}(L:A→L[ℝ]B)(u:Lp A 2 μ){g:Ω→B}(hg:MemLp g 2 μ):
    Integrable (fun x=>⟪L (u x),g x⟫_ℝ) μ:=by
  refine (L2.integrable_inner (𝕜:=ℝ) (L.compLpL 2 μ u) (hg.toLp g)).congr ?_
  filter_upwards [L.coeFn_compLpL u,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem increment_surface_memLp (hM:Hypersurface M){A:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
    {u:V→A}(hu:ContinuousOn u M):MemLp u 2 (surfaceMeasure M):=by
  apply (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable hM.1.measurableSet)).mpr
  exact surface_integrable_of_continuousOn hM (hu.norm.pow 2)

structure IncrementExteriorTests (M:Set V) where
  Gp : V→V
  Fp : V→V
  Gt : V→V
  Ft : V→V
  Gj : V→V
  Fj : V→V
  Gb : V→ℝ
  Fb : V→ℝ
  hGp : MemLp Gp 2 (sphereVolume n)
  hFp : MemLp Fp 2 (sphereVolume n)
  hGt : MemLp Gt 2 (sphereVolume n)
  hFt : MemLp Ft 2 (sphereVolume n)
  hGj : MemLp Gj 2 (surfaceMeasure M)
  hFj : MemLp Fj 2 (surfaceMeasure M)
  hGb : MemLp Gb 2 (surfaceMeasure M)
  hFb : MemLp Fb 2 (surfaceMeasure M)

def incrementExteriorTests (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ){N X Y:V→V}
    (hN:ContDiff ℝ ∞ N)(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):IncrementExteriorTests M:=by
  let A:=incrementWedgeTest (fun y=>⟪y,e⟫_ℝ) X Y
  let C:=incrementExteriorTestDiv X Y
  let Q:=incrementSurfaceWedgeTest M c e X Y
  let R:=incrementExteriorBoundaryError M c N e X Y
  have hA:ContinuousOn A (sphere 0 1):=increment_wedgeTest_continuousOn (contDiff_id.inner ℝ contDiff_const) hX hY
  have hC:=increment_testDiv_continuousOn hX hY
  have hQ:=increment_surfaceWedgeTest_continuousOn hM hc hX hY e
  have hR:=incrementExteriorBoundaryError_continuousOn hM hc hN hX hY e
  have hVξ:ContinuousOn (fun q=>-ξ q) (sphere (0:V) 1):=hξ.continuous.neg.continuousOn
  have hSξ:ContinuousOn (fun q=>-ξ q) M:=hξ.continuous.neg.continuousOn
  exact ⟨A,(fun q=>-ξ q • A q),C,(fun q=>-ξ q • C q - incrementWedgeTest ξ X Y q),
    Q,(fun q=>-ξ q • Q q),R,(fun q=>-ξ q*R q),
    sphere_memLp_of_continuousOn hA,sphere_memLp_of_continuousOn (hVξ.smul hA),
    sphere_memLp_of_continuousOn hC,
    sphere_memLp_of_continuousOn ((hVξ.smul hC).sub (increment_wedgeTest_continuousOn hξ hX hY)),
    increment_surface_memLp hM hQ,increment_surface_memLp hM (hSξ.smul hQ),
    increment_surface_memLp hM hR,increment_surface_memLp hM (hSξ.mul hR)⟩

end YauGap.Rotation
