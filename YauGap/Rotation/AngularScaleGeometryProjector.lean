module
public import YauGap.Rotation.AngularScaleGeometryPairs
public import YauGap.Rotation.ProjectorNormalMatrix
public import YauGap.Rotation.ProjectedGradientRegularAngle

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

theorem angularScale_projector_move_sq (b:OrthonormalBasis (Fin (n+2)) ℝ V)
    {v w:V} (hv:‖v‖=1) (hw:‖w‖=1) :
    ‖normalProjectorMatrix b v-normalProjectorMatrix b w‖^2≤2*‖v-w‖^2 := by
  rw [normalProjectorMatrix_dist_sq b hv hw,norm_sub_sq_real,hv,hw]
  have hI:=abs_real_inner_le_norm v w
  rw [hv,hw,mul_one] at hI
  nlinarith [sq_nonneg (1-⟪v,w⟫_ℝ)]

/-- True ambient projector pair bound from the transported normal sine.
This retains the extra geometric squared-distance term in source eq:pair. -/
theorem angularScale_projector_pair_point (b:OrthonormalBasis (Fin (n+2)) ℝ V)
    (N:S→V) (y x:S) (hy:‖N y‖=1) (hx:‖N x‖=1)
    (hTan:⟪(y:V),N y⟫_ℝ=0) (hd:dist (y:V) (x:V)≤1) :
    ENNReal.ofReal (‖normalProjectorMatrix b (N x)-normalProjectorMatrix b (N y)‖^2)≤
      4*angularScaleSineSq N y x+ENNReal.ofReal (16*(sphericalRotationDistance y x)^2) := by
  let T:=directSphereTransport (y:V) (x:V) (N y)
  let U:=normalProjectorMatrix b (N x)
  let W:=normalProjectorMatrix b T
  let Z:=normalProjectorMatrix b (N y)
  have hT:‖T‖=1:=(directSphereTransport_norm y x hTan).trans hy
  have hErr:‖T-N y‖≤2*sphericalRotationDistance y x:=by
    have h0:=projectedRegular_transport_error (mem_sphere_zero_iff_norm.mp y.property)
      (mem_sphere_zero_iff_norm.mp x.property) hTan hd
    dsimp [T]
    rw [hy,mul_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (projectedRegular_chord_le_rotationDistance y x) (by norm_num))
  have hMove:‖W-Z‖^2≤8*(sphericalRotationDistance y x)^2 :=
    (angularScale_projector_move_sq b hT hy).trans (by
      have hh:=pow_le_pow_left₀ (norm_nonneg _) hErr 2
      nlinarith [hh])
  have hAngle:‖U-W‖^2=2*(1-⟪N x,T⟫_ℝ^2):=normalProjectorMatrix_dist_sq b hx hT
  have hθ:0≤1-⟪N x,T⟫_ℝ^2:=by nlinarith [sq_nonneg ‖U-W‖]
  have hTri:‖U-Z‖≤‖U-W‖+‖W-Z‖:=by rw [show U-Z=(U-W)+(W-Z) by abel];exact norm_add_le _ _
  have hSq:=pow_le_pow_left₀ (norm_nonneg _) hTri 2
  have hReal:‖U-Z‖^2≤4*(1-⟪N x,T⟫_ℝ^2)+16*(sphericalRotationDistance y x)^2:=by
    nlinarith [hSq,hAngle,hMove,sq_nonneg (‖U-W‖-‖W-Z‖)]
  have hOf:=ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
    ENNReal.ofReal_ofNat] at hOf
  exact hOf

theorem angularScale_projector_pair_budget (η:Measure S)[SFinite η] (b:OrthonormalBasis (Fin (n+2)) ℝ V)
    (N:S→V) (hN:Measurable N) (hNu:∀x,‖N x‖=1)
    (hTan:∀ᵐ y:S ∂η,⟪y.val,N y⟫_ℝ=0)
    {s κ:ℝ} (hs:0<s) (hs1:s≤1) (hκ:0≤κ) (hRow:∀y,η (ball y s)≤ENNReal.ofReal (κ*s^n)):
    (∫⁻ y,∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator
      (fun x=>ENNReal.ofReal (‖normalProjectorMatrix b (N x)-normalProjectorMatrix b (N y)‖^2)) x∂η∂η)≤
      4*angularScaleGeoPair η (fun _=>1) N s+ENNReal.ofReal (16*κ*s^(n+2))*η univ := by
  let F(y:S):=∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>angularScaleSineSq N y x) x∂η
  have hMeas:Measurable F:=by
    have hD:Continuous (fun p:S×S=>sphericalRotationDistance p.1 p.2):=
      Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))
    exact ((angularScaleSineSq_measurable N hN).indicator (measurableSet_lt hD.measurable measurable_const)).lintegral_prod_right'
  have hPt:∀ᵐ y∂η,
      (∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator
      (fun x=>ENNReal.ofReal (‖normalProjectorMatrix b (N x)-normalProjectorMatrix b (N y)‖^2)) x∂η)≤
        4*F y+ENNReal.ofReal (16*κ*s^(n+2)) := by
    filter_upwards[hTan] with y hy
    have hGeo:MeasurableSet {x:S|sphericalRotationDistance y x<s}:=projectedGradientBall_measurable y s
    have hmF:Measurable (({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>angularScaleSineSq N y x)):=by
      exact ((angularScaleSineSq_measurable N hN).comp (measurable_const.prodMk measurable_id)).indicator hGeo
    calc
      _≤∫⁻ x,4*({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>angularScaleSineSq N y x) x+
          (ball y s).indicator (fun _=>ENNReal.ofReal (16*s^2)) x∂η:=by
        apply lintegral_mono
        intro x
        change ({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>ENNReal.ofReal (‖normalProjectorMatrix b (N x)-normalProjectorMatrix b (N y)‖^2)) x ≤ 4*({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>angularScaleSineSq N y x) x+(ball y s).indicator (fun _=>ENNReal.ofReal (16*s^2)) x
        by_cases hx:x∈{z:S|sphericalRotationDistance y z<s}
        · have hxl:sphericalRotationDistance y x<s:=hx
          have hD:=projectedRegular_chord_le_rotationDistance y x
          have hxB:x∈ball y s:=mem_ball.mpr (by rw [dist_comm];exact hD.trans_lt hxl)
          rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hxB]
          exact (angularScale_projector_pair_point b N y x (hNu _) (hNu _) hy
            (hD.trans (hxl.le.trans hs1))).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by
              have hnn:0≤sphericalRotationDistance y x:=Real.arccos_nonneg _
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hxl.le 2) (by norm_num))))
        · rw [indicator_of_notMem hx]
          exact zero_le
      _=4*F y+ENNReal.ofReal (16*s^2)*η (ball y s):=by
        change (∫⁻ x,(fun x=>4*({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>angularScaleSineSq N y x) x) x+(ball y s).indicator (fun _=>ENNReal.ofReal (16*s^2)) x∂η)=_
        rw [lintegral_add_left (show Measurable (fun x=>4*({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>angularScaleSineSq N y x) x) from measurable_const.mul hmF),lintegral_const_mul _ hmF,lintegral_indicator_const measurableSet_ball]
      _≤_:=by
        apply add_le_add le_rfl
        exact (mul_le_mul_right (hRow y) _).trans_eq (by
          rw [←ENNReal.ofReal_mul (by positivity),pow_add]
          congr 1
          ring)
  calc
    _≤∫⁻ y,4*F y+ENNReal.ofReal (16*κ*s^(n+2))∂η:=lintegral_mono_ae hPt
    _=4*(∫⁻ y,F y∂η)+ENNReal.ofReal (16*κ*s^(n+2))*η univ:=by
      rw [lintegral_add_left (show Measurable (fun y=>4*F y) from measurable_const.mul hMeas),lintegral_const_mul _ hMeas,lintegral_const]
    _=_:=by
      unfold F angularScaleGeoPair angularScaleWeight
      simp

end YauGap.Rotation
