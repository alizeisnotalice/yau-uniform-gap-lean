module
public import YauGap.Rotation.RootWedgeProjectedBridge

@[expose] public noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n
local notation "S"=>sphere (0:V) 1

theorem root_wedge_output_univ_eq_roundVolume : rootWedgePhysicalOutput (n:=n) univ=roundVolume n:=by
  have he:MeasurableEmbedding (Subtype.val:S→V):=MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  apply he.map_injective
  rw [root_wedge_output_map _ MeasurableSet.univ,Measure.restrict_univ,map_roundVolume]

/-- The actual chord ball is included in the actual geodesic 2h ball.
The masked volume gradient is either the original radial gradient or zero;
thus the actual root projected-energy integral is dominated by the literal
Lemma 5.5 geodesic average, using the true volume upper growth. -/
theorem root_wedge_projected_average_bridge {M P Q:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c) (ψ:V→ℝ) (v:V→V)
    (hv:∀x,‖x‖=1→v x=gradient (radialExtension ψ) x ∨ v x=0)
    {h C:ℝ}(hh:0<h)(hh₁:2*h≤1)(hC:0≤C)
    (hVol:∀x:V,(sphereVolume n) (ball x (2*h))≤ENNReal.ofReal (C*(2*h)^(n+1)))
    (hInt:∀y:S,Integrable (projectedGradientEnergy M ψ y) (projectedGradientBallProbability y (2*h))):
    rootWedgeProjectedEnergy n (rootWedgePhysicalSource M P) (rootWedgePhysicalOutput (n:=n) univ) h
      (fun y:S=>rootWedgeNormalExt M c y) (fun x:S=>v x)≤
      ENNReal.ofReal (C*2^(n+1))*(∫⁻ y:S,ENNReal.ofReal (projectedGradientBallEnergy M ψ y (2*h))∂rootWedgePhysicalSource M P):=by
  let μ:=rootWedgePhysicalSource M P
  let ν:=rootWedgePhysicalOutput (n:=n) univ
  let E₀(y:S):=ENNReal.ofReal (projectedGradientBallEnergy M ψ y (2*h))
  have hN (y:S)(hy:(y:V)∈M):
      (∫⁻ x in ball y h,(ENNReal.ofReal (rootWedgeProjected
        (fun y:S=>rootWedgeNormalExt M c y) (fun x:S=>v x) x y))^2∂ν)≤
      ENNReal.ofReal (C*(2*h)^(n+1))*E₀ y:=by
    let B:=projectedGradientBall y (2*h)
    have hB:MeasurableSet B:=projectedGradientBall_measurable y _
    have hsub:ball y h⊆B:=by
      intro x hx
      change sphericalRotationDistance y x<2*h
      exact (root_wedge_angle_le_two_chord x y).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hx) (by norm_num))
    have hBsub:B⊆ball y (2*h):=by
      intro x hx
      exact mem_ball.mpr ((root_wedge_chord_le_angle x y).trans_lt hx)
    have hMass:roundVolume n B≤ENNReal.ofReal (C*(2*h)^(n+1)):=by
      calc
        _≤roundVolume n (ball y (2*h)):=measure_mono hBsub
        _=(sphereVolume n) (ball (y:V) (2*h)):=by rw [←root_wedge_output_univ_eq_roundVolume,root_wedge_output_ball _ MeasurableSet.univ,Measure.restrict_univ]
        _≤_:=hVol y
    have hMeas:Measurable (projectedGradientEnergy M ψ y):=by
      have hm:=projectedGradient_transport_measurable hM ψ
      exact hm.comp (f:=fun x:S=>(y,x)) (measurable_const.prodMk measurable_id)
    have hEqProb : projectedGradientBallProbability y (2*h)=(roundVolume n B)⁻¹ • (roundVolume n).restrict B:=
      projectedGradientBallProbability_eq_roundVolume y (by positivity) hh₁
    have hBfin:roundVolume n B≠⊤:=measure_ne_top _ _
    have hBpos:roundVolume n B≠0:=by
      letI:IsProbabilityMeasure (projectedGradientBallProbability y (2*h)):=projectedGradientBallProbability_isProbability (by positivity) hh₁ y
      have hm:projectedGradientBallProbability y (2*h) univ=1:=measure_univ
      rw [hEqProb,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at hm
      intro h; rw [h,mul_zero] at hm; exact zero_ne_one hm
    have hEnergyEq : (∫⁻ x in B,ENNReal.ofReal (projectedGradientEnergy M ψ y x)∂roundVolume n)=roundVolume n B*E₀ y:=by
      have he : E₀ y=(∫⁻ x,ENNReal.ofReal (projectedGradientEnergy M ψ y x)∂projectedGradientBallProbability y (2*h)):=by
        unfold E₀ projectedGradientBallEnergy
        exact ofReal_integral_eq_lintegral_ofReal (hInt y) (ae_of_all _ fun _=>sq_nonneg _)
      rw [he,hEqProb,lintegral_smul_measure,smul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel hBpos hBfin,one_mul]
    calc
      _≤∫⁻ x in ball y h,ENNReal.ofReal (projectedGradientEnergy M ψ y x)∂ν:=by
        apply lintegral_mono
        intro x
        dsimp only
        rw [←ENNReal.ofReal_pow (show 0≤rootWedgeProjected (fun y:S=>rootWedgeNormalExt M c y) (fun x:S=>v x) x y from norm_nonneg _)]
        rcases hv x (mem_sphere_zero_iff_norm.mp x.property) with hxv|hxv
        · rw [show rootWedgeProjected (fun y:S=>rootWedgeNormalExt M c y) (fun x:S=>v x) x y=
              rootWedgeProjected (fun y:S=>rootWedgeNormalExt M c y) (fun x:S=>gradient (radialExtension ψ) x) x y by simp[rootWedgeProjected,hxv],
            root_wedge_projected_eq_actual_energy hM hc ψ x y hy]
        · simp [rootWedgeProjected,rootWedgeTangential,directSphereTransport,hxv,projectedGradientEnergy]
      _≤∫⁻ x in B,ENNReal.ofReal (projectedGradientEnergy M ψ y x)∂roundVolume n:=by
        rw [show ν=roundVolume n from root_wedge_output_univ_eq_roundVolume]
        exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      _=roundVolume n B*E₀ y:=hEnergyEq
      _≤_:=mul_le_mul_left hMass _
  unfold rootWedgeProjectedEnergy
  calc
    _≤ENNReal.ofReal (1/h^(n+1))*(∫⁻ y,ENNReal.ofReal (C*(2*h)^(n+1))*E₀ y∂μ):=by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards[root_wedge_source_ae hM hP] with y hy
      exact hN y hy
    _=_:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      congr 1
      rw [mul_pow]
      field_simp

end YauGap.Rotation
