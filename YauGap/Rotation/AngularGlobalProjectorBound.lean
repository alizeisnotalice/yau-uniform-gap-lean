module
public import YauGap.Rotation.AngularGlobalProjectorMeasure

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 3000000

theorem angularGlobal_restricted_ball_norm {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {d κ s:ℝ}(hd:0<d)(hκ:0≤κ)(hs:0<s)
    (hRow:∀x,((ENNReal.ofReal d•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    ∀x:S,(sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P) (ball x s) ≤
      ENNReal.ofReal ((κ/(d*W))*s^n):=by
  let v:=ENNReal.ofReal d*roundVolume n univ
  let η:=(sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P)
  have hV:0<d*W:=mul_pos hd (roundVolume_mass_pos n)
  have hv:v=ENNReal.ofReal (d*W):=by
    have hW:ENNReal.ofReal ((roundVolume n).real univ)=roundVolume n univ:=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [ENNReal.ofReal_mul hd.le,hW]
  intro x
  have hMap:=angularGlobal_restrict_map_scale hM hP d
  have h:=hRow x.val
  rw [←hMap,Measure.map_apply measurable_subtypeVal measurableSet_ball,Measure.smul_apply] at h
  change v*η (ball x s)≤_ at h
  rw [hv] at h
  have he:ENNReal.ofReal (κ*s^n)=ENNReal.ofReal (d*W)*ENNReal.ofReal ((κ/(d*W))*s^n):=by
    rw [←ENNReal.ofReal_mul hV.le]
    congr 1
    field_simp [hd.ne',(roundVolume_mass_pos n).ne']
  rw [he] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hV).ne' ENNReal.ofReal_ne_top).mp h

/-- Actual lifted projector pair inequality for one plateau of the sharp
angular family. The two scaling factors cancel exactly; the only extra
term is the ambient curvature (angle squared) contribution. -/
theorem angularGlobal_projector_plateau_bound (n:ℕ)(hn:2≤n):
    ∃ δ C:ℝ,0<δ∧0<C∧∀ {M P:Set (LocalAmbient n)}(hM:Hypersurface M)(hP:MeasurableSet P)
      {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
      (a:RoundSphere n)(w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
      ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
        {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
        (A:RoundSphere n→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
      (∀x:RoundSphere n,x.val∈P→A x=1)→
      ∀{d κ s B:ℝ},0<d→0≤κ→0<s→s≤1→2*s<δ→0≤B→MeasurableSet (shortRotationBall (LocalAmbient n) (2*s))→
      let μP:=(ENNReal.ofReal d•surfaceMeasure M).restrict P
      (∀x,μP (ball x s)≤ENNReal.ofReal (κ*s^n))→
      (ENNReal.ofReal d*roundVolume n univ)^2*ENNReal.ofReal
        (angularScaleSharpIntegral μ ν w (2*s) (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c))≤ENNReal.ofReal B→
      (∫y,∫x,({x:LocalAmbient n|projectorVariableAngle y x<s}).indicator
        (fun x=>‖projectorVariableMatrix M c y-projectorVariableMatrix M c x‖^2) x∂μP∂μP)≤
          C*s^(n+1)*B+16*κ*s^(n+2)*μP.real univ :=by
  obtain ⟨δ,C,hδ,hC,hJ⟩:=angularScale_J_bound n hn
  refine ⟨δ,4*C,hδ,by positivity,?_⟩
  intro M P hM hP c hc a w hw haw μ _ _ ν _ _ A hA hAb hUnit d κ s B hd hκ hs hs1 hsδ hB hBall
  dsimp only
  intro hRow hSharp
  let m:=sphericalSurfaceMeasure M
  let η:=m.restrict (Subtype.val ⁻¹' P)
  let μP:Measure (LocalAmbient n):=(ENNReal.ofReal d•surfaceMeasure M).restrict P
  let N:=physicalSurfaceNormal M c
  let v:=ENNReal.ofReal d*roundVolume n univ
  let L:=d*((roundVolume n).real univ)
  have hL:0<L:=mul_pos hd (roundVolume_mass_pos n)
  have hv:v=ENNReal.ofReal L:=by
    have hW:ENNReal.ofReal ((roundVolume n).real univ)=roundVolume n univ:=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [ENNReal.ofReal_mul hd.le,hW]
  haveI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  haveI:IsFiniteMeasure (ENNReal.ofReal d•surfaceMeasure M):=Measure.smul_finite _ ENNReal.ofReal_ne_top
  haveI:IsFiniteMeasure μP:=inferInstance
  haveI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  haveI:IsFiniteMeasure η:=inferInstance
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have hTan:=physicalSurfaceNormal_tangent_ae hM hc
  have hJ':=hJ a w hw haw (μ:=μ) (ν:=ν) m A N hA hNm hAb hNu hTan hs hsδ hBall
    (Subtype.val ⁻¹' P) (hP.preimage measurable_subtypeVal) hUnit
  have hGeo:angularScaleGeoPair η (fun _=>1) N s ≤
      ENNReal.ofReal (C*s^(n+1))*ENNReal.ofReal (angularScaleSharpIntegral μ ν w (2*s) m A N):=by
    have h:=mul_le_mul_right hJ' (ENNReal.ofReal (s^n))
    unfold angularScaleJ_sq at h
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show s^n*(1/s^n)=1 by field_simp [hs.ne'],
      ENNReal.ofReal_one,one_mul,←mul_assoc,←ENNReal.ofReal_mul (by positivity)] at h
    rw [show s^n*(C*s)=C*s^(n+1) by rw [pow_succ];ring] at h
    simpa only [angularScaleGeoPair,angularScaleWeight,one_mul,ENNReal.ofReal_one] using h
  have hR:=angularGlobal_restricted_ball_norm hM hP hd hκ hs hRow
  have hPj:=angularScale_projector_pair_budget η (EuclideanSpace.basisFun (Fin (n+2)) ℝ) N hNm hNu
    (ae_restrict_of_ae hTan) hs hs1 (div_nonneg hκ hL.le) hR
  have hMass:v*η univ=μP univ:=by
    have hMap:=angularGlobal_restrict_map_scale hM hP d
    have h:=congrArg (fun μ:Measure (LocalAmbient n)=>μ univ) hMap
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ,Measure.smul_apply] at h
    exact h
  have hPMass:ENNReal.ofReal (μP.real univ)=μP univ:=ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h1:v^2*(4*angularScaleGeoPair η (fun _=>1) N s)≤ENNReal.ofReal ((4*C)*s^(n+1)*B):=by
    calc
      _≤v^2*(4*(ENNReal.ofReal (C*s^(n+1))*ENNReal.ofReal (angularScaleSharpIntegral μ ν w (2*s) m A N))):=
        mul_le_mul_right (mul_le_mul_right hGeo _) _
      _=(4*ENNReal.ofReal (C*s^(n+1)))*(v^2*ENNReal.ofReal (angularScaleSharpIntegral μ ν w (2*s) m A N)):=by ring
      _≤(4*ENNReal.ofReal (C*s^(n+1)))*ENNReal.ofReal B:=mul_le_mul_right hSharp _
      _=_:=by
        rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have h2:v^2*(ENNReal.ofReal (16*(κ/L)*s^(n+2))*η univ)=
      ENNReal.ofReal (16*κ*s^(n+2)*μP.real univ):=by
    calc
      _=(v*ENNReal.ofReal (16*(κ/L)*s^(n+2)))*(v*η univ):=by ring
      _=ENNReal.ofReal (16*κ*s^(n+2))*μP univ:=by
        rw [hMass,hv,←ENNReal.ofReal_mul hL.le]
        congr 2
        field_simp [hL.ne'] <;> ring
      _=_:=by rw [←hPMass,←ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (by positivity))).mp
  rw [angularGlobal_projector_pair_lintegral hM hP hc d s]
  change v^2*_≤_
  refine (mul_le_mul_right hPj _).trans ?_
  rw [mul_add,h2,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add_left h1 _

end YauGap.Rotation
