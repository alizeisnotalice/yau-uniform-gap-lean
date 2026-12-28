module
public import YauGap.Rotation.ExponentialScalarSmoothPair

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem continuous_vector_zero_of_energy {p:S→V}(hp:Continuous p)(hE:∫x:S,‖p x‖^2∂ρ=0):∀x:S,p x=0:=by
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI:=sphereProbability_openPos n
  have hC:Continuous (fun x:S=>‖p x‖^2):=hp.norm.pow 2
  have hI:Integrable (fun x:S=>‖p x‖^2) ρ:=hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAe:∀ᵐ x:S∂ρ,‖p x‖^2=0:=(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hI).mp hE
  have hEq:EqOn (fun x:S=>‖p x‖^2) (fun _=>0) univ:=
    eqOn_open_of_ae_eq (ae_restrict_of_ae hAe) isOpen_univ hC.continuousOn continuousOn_const
  intro x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hEq (mem_univ _)))

theorem roundGradient_smooth {u:V→ℝ}(hu:ContDiff ℝ ∞ u):ContDiff ℝ ∞ (roundGradient u):=
  contDiff_iff_contDiffAt.mpr fun _=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hu.contDiffAt)

set_option maxHeartbeats 1000000 in
/-- Genuine derivative commutation with a smooth rotation density. -/
theorem smoothedScalarGradient_identity (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D){u:S→ℝ}{p:S→V}(hu:Measurable u)(hp:Measurable p)
    {C:ℝ}(huB:∀x,‖u x‖≤C)(hpB:∀x,‖p x‖≤C)(hpTan:∀x:S,⟪(x:V),p x⟫_ℝ=0)
    (hWeak:∀Y:V→V,ContDiff ℝ ∞ Y→(∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0)→
      (∫x:S,u x*sphereDivergence (radialTangentField Y) x∂ρ)+∫x:S,⟪p x,Y x⟫_ℝ∂ρ=0):
    ∃ U:V→ℝ,ContDiff ℝ ∞ U∧
      (∀x:S,U x=smoothVolumeReceiver μ D smoothScalarAction u x)∧
      ∀x:S,roundGradient U x=smoothVolumeReceiver μ D smoothVectorAction p x:=by
  obtain ⟨U,hU,hUe⟩:=smoothVolumeScalar_ext_global μ hD hu huB
  obtain ⟨P,hP,hPe⟩:=smoothVolumeVector_ext_global μ hD hp hpB
  let Y(q:V):V:=P q-roundGradient U q
  have hY:ContDiff ℝ ∞ Y:=hP.sub (roundGradient_smooth hU)
  have hYt(q:V)(hq:‖q‖=1):⟪q,Y q⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    have hPt:⟪q,P q⟫_ℝ=0:=by
      change ⟪(x:V),P x⟫_ℝ=0
      rw [hPe]
      exact smoothVolumeVector_tangent μ hD.continuous hp hpB hpTan x
    unfold Y
    rw [inner_sub_right,hPt,show ⟪q,roundGradient U q⟫_ℝ=0 from inner_sphereProjectedGradient_position hq,sub_zero]
  let j(x:S):ℝ:=sphereDivergence (radialTangentField Y) x
  let v(x:S):V:=Y x
  have hJc:Continuous j:=continuousOn_univ.mp ((show ContinuousOn (sphereDivergence (radialTangentField Y)) (sphere (0:V) 1) from by
    intro q hq
    have hq0:q≠0:=by intro h;have H:=mem_sphere_zero_iff_norm.mp hq;simp [h] at H
    exact (continuousAt_sphereDivergence_of_contDiffAt ((contDiffAt_radialTangentField hq0 hY.contDiffAt).of_le (by simp))).continuousWithinAt).comp
      continuous_subtypeVal.continuousOn (fun x _=>x.property))
  have hVc:Continuous v:=hY.continuous.comp continuous_subtypeVal
  obtain ⟨E,_,hJB⟩:=continuous_sphere_bounded hJc
  obtain ⟨F,_,hVB⟩:=continuous_sphere_bounded hVc
  have h1:=smoothVolume_scalar_pair_groupFirst μ hD.continuous hu hJc.measurable
    (fun x=>(huB x).trans (le_max_left C E)) (fun x=>(hJB x).trans (le_max_right C E))
  have h2:=smoothVolume_vector_pair_groupFirst μ hD.continuous hp hVc.measurable
    (fun x=>(hpB x).trans (le_max_left C F)) (fun x=>(hVB x).trans (le_max_right C F))
  have hSum:(∫x:S,U x*j x∂ρ)+(∫x:S,⟪Y x,P x⟫_ℝ∂ρ)=0:=by
    have h₀:(∫x:S,U x*j x∂ρ)=∫x:S,j x*smoothVolumeReceiver μ D smoothScalarAction u x∂ρ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by change U x*j x=_;rw [hUe,mul_comm]
    rw [h₀,h1.2]
    have h₁:(∫x:S,⟪Y x,P x⟫_ℝ∂ρ)=∫x:S,⟪v x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by change ⟪Y x,P x⟫_ℝ=_;rw [hPe]
    rw [h₁,h2.2,←integral_add h1.1 h2.1]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro R
    let e:=Unitary.linearIsometryEquiv R.1
    have hW:=hWeak (rotateVector e.symm Y) (rotateVector_smooth e.symm hY) (rotateVector_sphere_tangent e.symm hYt)
    have hJ(y:S):j (rotationEvaluation y R)=sphereDivergence (radialTangentField (rotateVector e.symm Y)) y:=by
      have h:=sphereDivergence_radial_rotate e.symm hY (q:=e (y:V)) ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp y.property))
      rw [e.symm_apply_apply] at h
      exact h.symm
    have hV(y:S):rotateSphereVector R⁻¹ v y=rotateVector e.symm Y y:=rotateSphereVector_inv_restrict R Y y
    change D (stabilizerValue 0 R)*(∫y:S,u y*j (rotationEvaluation y R)∂ρ)+
      D (stabilizerValue 0 R)*(∫y:S,⟪p y,rotateSphereVector R⁻¹ v y⟫_ℝ∂ρ)=0
    simp_rw [hJ,hV]
    rw [←mul_add,hW,mul_zero]
  have hSt:=normalized_scalar_stokes hU hY hYt
  have hSt':(∫x:S,U x*j x∂ρ)+(∫x:S,⟪Y x,roundGradient U x⟫_ℝ∂ρ)=0:=by
    have he:(∫x:S,⟪Y x,roundGradient U x⟫_ℝ∂ρ)=∫x:S,⟪roundGradient U x,Y x⟫_ℝ∂ρ:=integral_congr_ae (ae_of_all _ fun x=>real_inner_comm _ _)
    rw [he]
    exact hSt
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hF:Integrable (fun x:S=>⟪Y x,P x⟫_ℝ) ρ:=(hVc.inner (hP.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG:Integrable (fun x:S=>⟪Y x,roundGradient U x⟫_ℝ) ρ:=(hVc.inner ((roundGradient_smooth hU).continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE:∫x:S,‖Y x‖^2∂ρ=0:=by
    calc
      _=∫x:S,⟪Y x,P x⟫_ℝ-⟪Y x,roundGradient U x⟫_ℝ∂ρ:=by
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by
          change ‖Y x‖^2=_
          rw [←real_inner_self_eq_norm_sq]
          exact inner_sub_right _ _ _
      _=(∫x:S,⟪Y x,P x⟫_ℝ∂ρ)-(∫x:S,⟪Y x,roundGradient U x⟫_ℝ∂ρ):=integral_sub hF hG
      _=0:=by linarith only [hSum,hSt']
  have h0:=continuous_vector_zero_of_energy hVc hE
  refine ⟨U,hU,hUe,fun x=>?_⟩
  have h:=sub_eq_zero.mp (h0 x)
  change P x=roundGradient U x at h
  rw [←h,hPe]

end YauGap.Rotation
