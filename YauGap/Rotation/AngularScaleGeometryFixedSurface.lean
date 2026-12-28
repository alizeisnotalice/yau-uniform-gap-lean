module
public import YauGap.Rotation.AngularScaleGeometryFixedIntegral
public import YauGap.Rotation.SurfaceDivergenceContinuity
public import YauGap.Rotation.ExponentialPoissonChargeMass

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem angularScale_surface_fixed_growth {M:Set V}(hM:Hypersurface M):
    ∃ κ:ℝ,0≤κ∧∀ (y:S) (t:ℝ),0<t→sphericalSurfaceMeasure M (ball y t)≤ENNReal.ofReal (κ*t^n) := by
  obtain ⟨κ,hκ,hG⟩:=surfaceDivergence_global_growth hM
  let v:=roundVolume n univ
  have hv:v≠0:=by
    intro h
    have H:=roundVolume_mass_pos n
    change 0<v.toReal at H
    rw [h,ENNReal.toReal_zero] at H
    exact lt_irrefl _ H
  have hFin:v⁻¹≠⊤:=ENNReal.inv_ne_top.mpr hv
  refine ⟨v⁻¹.toReal*κ,by positivity,?_⟩
  intro y t ht
  have he:sphericalSurfaceMeasure M (ball y t)=v⁻¹*surfaceMeasure M (ball (y:V) t):=by
    calc
      _=((sphericalSurfaceMeasure M).map Subtype.val) (ball (y:V) t):=by rw [Measure.map_apply measurable_subtypeVal measurableSet_ball];rfl
      _=_:=by rw [sphericalSurfaceMeasure_map hM,Measure.smul_apply,smul_eq_mul]
  rw [he]
  calc
    _≤v⁻¹*ENNReal.ofReal (κ*t^n):=mul_le_mul_right (hG y t ht) _
    _=_:=by
      calc
        _=ENNReal.ofReal ((v⁻¹).toReal)*ENNReal.ofReal (κ*t^n):=by rw [ENNReal.ofReal_toReal hFin]
        _=_:=by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;ring

theorem angularScale_surface_normal_lipschitz {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c):
    ∃ L:ℝ,0≤L∧∀ (y:S), (y:V)∈M→∀ (x:S),(x:V)∈M→
      ‖physicalSurfaceNormal M c x-physicalSurfaceNormal M c y‖≤L*dist y.val x.val := by
  obtain ⟨L,hL⟩:=surfaceDivergence_normal_lipschitz hM hc
  refine ⟨L,by positivity,?_⟩
  intro y hy x hx
  unfold physicalSurfaceNormal
  rw [if_pos hx,if_pos hy,←dist_eq_norm,dist_comm (y:V)]
  exact hL.dist_le_mul x hx y hy

/-- The actual fixed smooth hypersurface has a finite local supremum of
the exact sharp angular integral. This assertion uses the actual global
surface growth and actual smooth normal Lipschitz constant, not a
dimension-uniform regularity assumption about the approximating sequence. -/
theorem angularScale_fixed_surface_finite (n:ℕ)(hn:2≤n):
    ∃ δ:ℝ,0<δ∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c),
    ∃ B:ℝ,0≤B∧∀ (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A:RoundSphere n→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
    ∀ {t:ℝ},0<t→t<δ→MeasurableSet (shortRotationBall (LocalAmbient n) t)→
      ENNReal.ofReal (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure M) A
        (physicalSurfaceNormal M c))≤ENNReal.ofReal B := by
  obtain ⟨δ,C,hδ,hC,hEst⟩:=angularScale_fixed_integral_bound n hn
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro M hM c hc
  obtain ⟨L,hL,hLip⟩:=angularScale_surface_normal_lipschitz hM hc
  obtain ⟨κ,hκ,hG⟩:=angularScale_surface_fixed_growth hM
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  refine ⟨C*((L+2)^2+1)*κ*(sphericalSurfaceMeasure M).real univ,by positivity,?_⟩
  intro a w hw haw μ _ _ ν _ _ A hA hAb t ht htδ hBall
  let η:Measure (RoundSphere n):=sphericalSurfaceMeasure M
  haveI:IsFiniteMeasure η:=sphericalSurfaceMeasure_finite hM
  let N:(RoundSphere n)→(LocalAmbient n):=physicalSurfaceNormal M c
  have hηA:angularScaleWeightedMeasure η A≤η:=angularScaleWeightedMeasure_le η A (fun x=>(hAb x).2)
  have hRow(y:(RoundSphere n)):angularScaleWeightedMeasure η A (ball y t)≤ENNReal.ofReal (κ*t^n):=
    (hηA _).trans (hG y t ht)
  have hQ:∀ᵐ y:(RoundSphere n)∂η,y∈{y:(RoundSphere n)|(y:(LocalAmbient n))∈M}:=sphericalSurfaceMeasure_ae hM
  have hT(y:(RoundSphere n))(hy:y∈{y:(RoundSphere n)|(y:(LocalAmbient n))∈M}):⟪y.val,N y⟫_ℝ=0:=by
    change (y:(LocalAmbient n))∈M at hy
    dsimp only [N,physicalSurfaceNormal]
    rw [if_pos hy]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hy).2.2.1
  have hBound:=hEst a w hw haw (μ:=μ) (ν:=ν) ht (htδ.trans_le (min_le_left _ _)) hBall
    η A N hA hNm hAb hNu {y:(RoundSphere n)|(y:(LocalAmbient n))∈M} L κ hL hκ hQ hT hLip hRow
  refine hBound.trans ?_
  calc
    _≤ENNReal.ofReal (C*((L+2)^2+1)*κ)*η univ:=by
      apply mul_le_mul'
      · apply ENNReal.ofReal_le_ofReal
        exact mul_le_of_le_one_right (by positivity) (htδ.le.trans (min_le_right _ _))
      · exact hηA _
    _=_:=by
      calc
        _=ENNReal.ofReal (C*((L+2)^2+1)*κ)*ENNReal.ofReal (η.real univ):=by rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top η univ)]
        _=_:=by rw [←ENNReal.ofReal_mul (by positivity)]

end YauGap.Rotation
