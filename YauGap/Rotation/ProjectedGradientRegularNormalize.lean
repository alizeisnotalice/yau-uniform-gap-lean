module
public import YauGap.Rotation.ProjectedGradientRegularPatch
public import YauGap.Rotation.ProjectedGradientDistanceFinite
public import YauGap.Rotation.ExponentialPhysicalWeak

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
set_option maxHeartbeats 1800000
open Geometry Harmonic Hodge Separation Sampling Limit

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem projectedRegular_chord_le_rotationDistance (y x:S) :
    dist (y:V) (x:V)≤sphericalRotationDistance y x := by
  let l:=sphericalRotationDistance y x
  have hl:0≤l:=Real.arccos_nonneg _
  have hlπ:l≤Real.pi:=Real.arccos_le_pi _
  have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have hx:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have hi:|⟪(y:V),(x:V)⟫_ℝ|≤1:=(abs_real_inner_le_norm _ _).trans_eq (by rw [hy,hx,mul_one])
  have hcos:Real.cos l=⟪(y:V),(x:V)⟫_ℝ:=Real.cos_arccos (abs_le.mp hi).1 (abs_le.mp hi).2
  have hsin:0≤Real.sin (l/2):=Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hdist:dist (y:V) (x:V)=2*Real.sin (l/2):=by
    have hh:dist (y:V) (x:V)^2=(2*Real.sin (l/2))^2:=by
      rw [dist_eq_norm,norm_sub_sq_real,hy,hx,←hcos]
      have h := Real.cos_two_mul (l/2)
      rw [show 2*(l/2)=l by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (l/2)]
    nlinarith [dist_nonneg (x:=(y:V)) (y:=(x:V)), mul_nonneg (by norm_num : 0≤(2:ℝ)) hsin]
  rw [hdist]
  linarith [Real.sin_le (show 0≤l/2 by positivity)]

def projectedRegular_energy (M:Set V) (ψ:V→ℝ) (y x:V):ℝ≥0∞ :=
  ENNReal.ofReal ‖surfaceTangent M y (directSphereTransport x y (gradient (radialExtension ψ) x))‖

theorem projectedRegular_energy_measurable {M:Set V} (hM:Hypersurface M) (ψ:V→ℝ) :
    Measurable (Function.uncurry (projectedRegular_energy M ψ)) := by
  have hP:=surfaceTangent_joint_measurable_projDist hM
  have hG:Measurable (fun x=>gradient (radialExtension ψ) x):=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.continuous.measurable.comp (measurable_fderiv ℝ _)
  have hT:Measurable (fun p:V×V=>directSphereTransport p.2 p.1 (gradient (radialExtension ψ) p.2)):=
    (directSphereTransport_joint_measurable (n:=n)).comp
      (measurable_snd.prodMk (measurable_fst.prodMk (hG.comp measurable_snd)))
  exact (hP.comp (measurable_fst.prodMk hT)).norm.ennreal_ofReal

/-- The literal geodesic ball average is controlled by a chord-ball raw
integral with the true dimensional normalization h^{-(n+1)}. -/
theorem projectedRegular_average_raw_point :
    ∃ C>0,∀ (M:Set (E (n+2))) (hM:Hypersurface M) (ψ:E (n+2)→ℝ) (y:RoundSphere n)
    {h:ℝ},0<h→h≤1→
    ENNReal.ofReal (projectedGradientBallEnergy M ψ y h)≤
      ENNReal.ofReal (C/h^(n+1))*
        (∫⁻ x in ball (y:E (n+2)) h,projectedRegular_energy M ψ y x^2∂sphereVolume n) := by
  obtain ⟨a,ha,hLower⟩:=projectedGradientBall_probability_lower (n:=n)
  let m:=roundVolume n univ
  have hm0:m≠0:=by intro h; have hh:=roundVolume_mass_pos n; change 0<m.toReal at hh; simp [h] at hh
  have hmT:m≠⊤:=measure_ne_top _ _
  let C:=1/(a*m.toReal)
  have hC:0<C:=one_div_pos.mpr (mul_pos ha (ENNReal.toReal_pos hm0 hmT))
  refine ⟨C,hC,?_⟩
  intro M hM ψ y h hh hh1
  let B:=projectedGradientBall y h
  let F:=fun x:S=>ENNReal.ofReal (projectedGradientEnergy M ψ y x)
  let G:=fun x:V=>projectedRegular_energy M ψ y x^2
  have hG:Measurable G:=((projectedRegular_energy_measurable hM ψ).comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hFG(x:S):F x=G x:=by
    unfold F G projectedGradientEnergy projectedRegular_energy
    rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  have hInt:ENNReal.ofReal (projectedGradientBallEnergy M ψ y h)≤
      ∫⁻ x,F x∂projectedGradientBallProbability y h:=by
    unfold projectedGradientBallEnergy
    by_cases hI:Integrable (projectedGradientEnergy M ψ y) (projectedGradientBallProbability y h)
    · rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x=>sq_nonneg _)]
    · rw [integral_undef hI,ENNReal.ofReal_zero];exact zero_le
  have hMass:=hLower y h hh hh1
  have hInv:(ρ B)⁻¹≤(ENNReal.ofReal (a*h^(n+1)))⁻¹:=ENNReal.inv_le_inv.mpr hMass
  have hSub:B⊆Subtype.val ⁻¹' ball (y:V) h:=by
    intro x hx
    have hD:sphericalRotationDistance y x<h:=hx
    exact mem_ball.mpr ((projectedRegular_chord_le_rotationDistance x y).trans_lt (by
      -- spherical distance is symmetric by its defining scalar inner product
      simpa only [sphericalRotationDistance,real_inner_comm (x:V) (y:V)] using hD))
  have hMap:Measure.map (Subtype.val:S→V) ρ=m⁻¹ • sphereVolume n:=by
    rw [sphericalProbability_eq_roundProbability_all,roundProbability,Measure.map_smul,map_roundVolume]
    exact measurable_subtypeVal.aemeasurable
  have hL: (∫⁻ x in B,F x∂ρ)≤m⁻¹*(∫⁻ x in ball (y:V) h,G x∂sphereVolume n):=by
    calc
      _≤∫⁻ x in Subtype.val ⁻¹' ball (y:V) h,F x∂ρ:=
        lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
      _=∫⁻ x,(ball (y:V) h).indicator G x∂(Measure.map Subtype.val ρ):=by
        rw [lintegral_map ((hG.indicator measurableSet_ball)) measurable_subtypeVal,
          ←lintegral_indicator (measurableSet_ball.preimage measurable_subtypeVal)]
        apply lintegral_congr
        intro x
        change (Subtype.val ⁻¹' ball (y:V) h).indicator F x=(ball (y:V) h).indicator G (x:V)
        by_cases hx:(x:V)∈ball (y:V) h
        · rw [indicator_of_mem hx,indicator_of_mem (show x∈Subtype.val ⁻¹' ball (y:V) h from hx),hFG]
        · rw [indicator_of_notMem hx,indicator_of_notMem (show x∉Subtype.val ⁻¹' ball (y:V) h from hx)]
      _=_:=by
        rw [hMap,lintegral_smul_measure,smul_eq_mul,lintegral_indicator measurableSet_ball]
  have hFinal:= hInt.trans (show (∫⁻ x,F x∂projectedGradientBallProbability y h)≤
      (ENNReal.ofReal (a*h^(n+1)))⁻¹*(m⁻¹*(∫⁻ x in ball (y:V) h,G x∂sphereVolume n)) from by
    unfold projectedGradientBallProbability
    rw [lintegral_smul_measure,smul_eq_mul]
    exact mul_le_mul' hInv hL)
  have he:(ENNReal.ofReal (a*h^(n+1)))⁻¹*m⁻¹=ENNReal.ofReal (C/h^(n+1)):=by
    rw [←ENNReal.ofReal_toReal hmT,←ENNReal.ofReal_inv_of_pos (by positivity : 0<a*h^(n+1)),
      ←ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm0 hmT),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [C]
    field_simp [ha.ne',hh.ne',(ENNReal.toReal_pos hm0 hmT).ne']
  calc
    _≤(ENNReal.ofReal (a*h^(n+1)))⁻¹*(m⁻¹*(∫⁻ x in ball (y:V) h,G x∂sphereVolume n)):=hFinal
    _=_:=by rw [←mul_assoc,he]

end YauGap.Rotation
