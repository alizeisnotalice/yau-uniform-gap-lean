module
public import YauGap.Rotation.ExponentialAngularCompactIdentity
public import YauGap.Rotation.SurfaceDivergenceTraceWeak
public import YauGap.Hodge.TraceGradient
public import YauGap.Green.Ambient

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
set_option maxHeartbeats 3000000
local notation "V" => LocalAmbient n

theorem surfaceGradient_position_inner_zero {M:Set V}(hM:Hypersurface M){y:V}(hy:y∈M)(b:V→ℝ):
    ⟪surfaceGradient M b y,y⟫_ℝ=0:=by
  unfold surfaceGradient
  obtain ⟨U,X,hP,x,hx,rfl⟩:=hM.2.2.2.1 y hy
  rw [surfaceTangent_eq_chart hP hx]
  change ⟪tangentProjection X x (gradient b (X x)),X x⟫_ℝ=0
  rw [tangentProjection,Submodule.inner_starProjection_left_eq_right]
  change ⟪gradient b (X x),tangentProjection X x (X x)⟫_ℝ=0
  have hU:∀ᶠ y in 𝓝 x,y∈U:=hP.1.mem_nhds hx
  have hh:∀ᶠ y in 𝓝 x,‖X y‖=1:=hU.mono fun y hy=>hM.2.2.1 _ (Area.patch_image_subset hP Subset.rfl ⟨y,hy,rfl⟩)
  rw [tangentProjection_position_eq_zero ((hP.2.1.contDiffAt (hP.1.mem_nhds hx)).differentiableAt (by simp)) hh,inner_zero_right]

/-- The coordinate distribution identity determines the actual intrinsic
pairing with every smooth surface gradient, not just constant test vectors.
The intermediate ambient extensions are actual chart-compatible smooth
extensions of the intrinsic gradient coordinates. -/
theorem compactTrace_pair_of_coordinate {M:Set V}(hM:Hypersurface M)
    {G L:V→ℝ}(hG:ContDiff ℝ ∞ G)(hΔ:YauGap.Green.IsLaplacian M G L)
    {U:V→ℝ}{H:V→V}(hHm:MemLp H 2 (surfaceMeasure M))
    (hUm:MemLp U 2 (surfaceMeasure M))
    (hPair:∀ (b:V→ℝ),ContDiff ℝ ∞ b→∀v:V,
      (∫ y,b y*⟪H y,v⟫_ℝ∂surfaceMeasure M)=
      ∫ y,U y*((n:ℝ)*b y*⟪v,y⟫_ℝ-⟪surfaceGradient M b y,v⟫_ℝ)∂surfaceMeasure M):
    (∫y,⟪surfaceGradient M G y,H y⟫_ℝ∂surfaceMeasure M)=
      -(∫y,L y*U y∂surfaceMeasure M):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let μ:=surfaceMeasure M
  choose B hB hBe using fun i:Fin (n+2)=>YauGap.Green.exists_extension hM
    (YauGap.Green.smoothAlong_gradient_component M hG (coordinateVector i))
  have hD:=YauGap.Green.laplacian_of_components hG hB hBe
  have hL(y:V)(hy:y∈M):L y=∑i,⟪coordinateVector i,surfaceGradient M (B i) y⟫_ℝ:=by
    obtain ⟨Q,X,hP,x,hx,rfl⟩:=hM.2.2.2.1 y hy
    exact (hΔ Q X hP x hx).symm.trans (hD Q X hP x hx)
  have hLhs:(∫y,⟪surfaceGradient M G y,H y⟫_ℝ∂μ)=
      ∑i:Fin (n+2),∫y,B i y*⟪H y,coordinateVector i⟫_ℝ∂μ:=by
    have hE:(fun y=>⟪surfaceGradient M G y,H y⟫_ℝ)=ᵐ[μ]
      fun y=>∑i:Fin (n+2),B i y*⟪H y,coordinateVector i⟫_ℝ:=by
      filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
      apply Eq.symm
      calc
        _=∑i,⟪surfaceGradient M G y,e i⟫_ℝ*⟪H y,e i⟫_ℝ:=by
          apply Finset.sum_congr rfl
          intro i _
          rw [hBe i hy]
          change ⟪coordinateVector i,surfaceGradient M G y⟫_ℝ*⟪H y,coordinateVector i⟫_ℝ=
            ⟪surfaceGradient M G y,coordinateVector i⟫_ℝ*⟪H y,coordinateVector i⟫_ℝ
          rw [real_inner_comm (coordinateVector i) (surfaceGradient M G y)]
        _=_:=by
          simpa only [real_inner_comm (H y)] using e.sum_inner_mul_inner (surfaceGradient M G y) (H y)
    rw [integral_congr_ae hE,integral_finsetSum]
    intro i _
    have hBi:=memLp_surface hM (hB i).continuous
    have hHi:MemLp (fun y:V=>⟪H y,coordinateVector i⟫_ℝ) 2 μ:=
      hHm.inner_const (coordinateVector i)
    exact hBi.integrable_mul hHi
  rw [hLhs]
  have hTerm(i:Fin (n+2)):=hPair (B i) (hB i) (coordinateVector i)
  have hEq:(∑i:Fin (n+2),∫y,B i y*⟪H y,coordinateVector i⟫_ℝ∂μ)=
      ∑i:Fin (n+2),∫y,U y*((n:ℝ)*B i y*⟪coordinateVector i,y⟫_ℝ-⟪surfaceGradient M (B i) y,coordinateVector i⟫_ℝ)∂μ:=
    Finset.sum_congr rfl fun i _=>hTerm i
  rw [hEq,←integral_finsetSum]
  · apply Eq.trans (integral_congr_ae ?_) (integral_neg _)
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [←Finset.mul_sum,Finset.sum_sub_distrib]
    have hZ:(∑i:Fin (n+2),(n:ℝ)*B i y*⟪coordinateVector i,y⟫_ℝ)=0:=by
      calc
        _=(n:ℝ)*(∑i:Fin (n+2),⟪surfaceGradient M G y,e i⟫_ℝ*⟪e i,y⟫_ℝ):=by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hBe i hy]
          change (n:ℝ)*⟪coordinateVector i,surfaceGradient M G y⟫_ℝ*⟪coordinateVector i,y⟫_ℝ=
            (n:ℝ)*(⟪surfaceGradient M G y,coordinateVector i⟫_ℝ*⟪coordinateVector i,y⟫_ℝ)
          rw [real_inner_comm (coordinateVector i) (surfaceGradient M G y)]
          ring
        _=(n:ℝ)*⟪surfaceGradient M G y,y⟫_ℝ:=by rw [e.sum_inner_mul_inner]
        _=0:=by rw [surfaceGradient_position_inner_zero hM hy,mul_zero]
    rw [hZ,zero_sub]
    have hLS:(∑i:Fin (n+2),⟪surfaceGradient M (B i) y,coordinateVector i⟫_ℝ)=L y:=by
      rw [hL y hy]
      exact Finset.sum_congr rfl fun i _=>real_inner_comm _ _
    rw [hLS]
    ring
  · intro i _
    have hCi:ContinuousOn (fun y:V=>(n:ℝ)*B i y*⟪coordinateVector i,y⟫_ℝ-
      ⟪surfaceGradient M (B i) y,coordinateVector i⟫_ℝ) M:=
      (((continuous_const.mul (hB i).continuous).mul (innerSL ℝ (coordinateVector i)).continuous).continuousOn).sub
        ((continuousOn_surfaceGradient hM.2.2.2.1 ((hB i).of_le (by simp))).inner continuousOn_const)
    have hCm: AEStronglyMeasurable (fun y:V=>(n:ℝ)*B i y*⟪coordinateVector i,y⟫_ℝ-
      ⟪surfaceGradient M (B i) y,coordinateVector i⟫_ℝ) μ:=by
      simpa only [μ,surfaceMeasure,Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)] using
        (hCi.aemeasurable (μ:=μ) hM.1.measurableSet).aestronglyMeasurable
    have hCmem:MemLp _ 2 μ:=(memLp_two_iff_integrable_sq hCm).mpr
      (surface_integrable_of_continuousOn hM (hCi.pow 2))
    exact hUm.integrable_mul hCmem

end YauGap.Rotation
