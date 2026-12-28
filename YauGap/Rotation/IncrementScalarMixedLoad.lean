module
public import YauGap.Rotation.IncrementScalarPolynomial

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

theorem increment_scalar_rotation_volume_sq (U:G){f:V→ℝ}(hf:Continuous f):
    (∫x,(f (stabilizerValue 0 U x))^2∂sphereVolume n)=
      ∫x,(f x)^2∂sphereVolume n:=by
  let R:=stabilizerValue (0:V) U
  have hP:=measurePreserving_rotationProbability U
  have hC:Continuous (fun x:S=>(f x)^2):=(hf.comp continuous_subtypeVal).pow _
  have hEq:(∫x:S,(f (R x))^2∂ρ)=∫x:S,(f x)^2∂ρ:=by
    calc
      _=∫x:S,(f x)^2∂((ρ).map (fun x=>rotationEvaluation x U)):=by
        -- integral_map uses precisely the actual evaluation pushforward
        exact (integral_map hP.measurable.aemeasurable hC.aestronglyMeasurable).symm
      _=_:=by rw [hP.map_eq]
  have hRI:=integral_roundProbability_ambient (fun x:V=>(f (R x))^2) ((hf.comp R.continuous).pow _).measurable
  have hI:=integral_roundProbability_ambient (fun x:V=>(f x)^2) (hf.pow _).measurable
  rw [hRI,hI] at hEq
  exact mul_left_cancel₀ (inv_ne_zero (roundVolume_mass_pos n).ne') hEq

/-- An actual mixed scalar rotation load, with an additional constant-coefficient
change of the scalar test. This is precisely what a matrix coefficient of
the tensor rotation has. Centering removes only the true volume mean. -/
theorem increment_mixed_load_inverse (hn:0<n):
    ∃ C P:ℝ,0<C∧0<P∧
      ∀ (e:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates e (0:V))
        {a a':V→ℝ}(ha:ContDiff ℝ ∞ a)(ha':ContDiff ℝ ∞ a'),
      roundRestrict a ha.continuous∈powerSpan (zonalLinear n).range→
      roundRestrict a' ha'.continuous∈powerSpan (zonalLinear n).range→
      let U:=stabilizerExp e (0:V) u
      let G₀(x:V):ℝ:=a x-a' (stabilizerValue 0 U⁻¹ x)
      let hG₀:ContDiff ℝ ∞ G₀:=ha.sub (ha'.comp (stabilizerValue 0 U⁻¹).contDiff)
      let c:=roundAverage n (roundRestrict G₀ hG₀.continuous)
      let L(x:V):ℝ:=G₀ x-c
      let A:=‖u‖*Real.sqrt (∫x,‖a x‖^2∂sphereVolume n)+
        Real.sqrt P*Real.sqrt (∫x,‖a x-a' x‖^2∂sphereVolume n)
      ∃ b:SmoothSphereTests n,
        (∀ x:S,roundLaplacian b.val x=L x) ∧
        (∫x,b.val x∂sphereVolume n)=0∧
        (∫x,‖roundGradient b.val x‖^2∂sphereVolume n)≤A^2∧
        (∫x,(b.val x)^2∂sphereVolume n)≤C*A^2∧
        ‖oneFormJetL2 (gradient b.val) (smooth_gradient_contDiff b.property)‖^2≤
          (∫x,(L x)^2∂sphereVolume n):=by
  obtain ⟨C,hC,hInv⟩:=increment_scalar_inverse_estimate (n:=n) hn
  obtain ⟨P,hP,hPoin⟩:=sphere_poincare n
  refine ⟨C,P,hC,hP,?_⟩
  intro e u a a' ha ha' haPoly haPoly'
  dsimp only
  let U:=stabilizerExp e (0:V) u
  let R:=stabilizerValue (0:V) U
  let I:=stabilizerValue (0:V) U⁻¹
  let G₀(x:V):ℝ:=a x-a' (I x)
  have hG₀:ContDiff ℝ ∞ G₀:=ha.sub (ha'.comp I.contDiff)
  let c:=roundAverage n (roundRestrict G₀ hG₀.continuous)
  let L(x:V):ℝ:=G₀ x-c
  have hL:ContDiff ℝ ∞ L:=hG₀.sub contDiff_const
  let m:=sphereVolume n
  let A:=‖u‖*Real.sqrt (∫x,‖a x‖^2∂m)+Real.sqrt P*Real.sqrt (∫x,‖a x-a' x‖^2∂m)
  have hA:0≤A:=by positivity
  have hGPoly:roundRestrict G₀ hG₀.continuous∈powerSpan (zonalLinear n).range:=by
    have he:roundRestrict G₀ hG₀.continuous=
      roundRestrict a ha.continuous-incrementRotateScalarMap U⁻¹ (roundRestrict a' ha'.continuous):=by ext x;rfl
    rw [he]
    exact (powerSpan (zonalLinear n).range).sub_mem haPoly (incrementRotateScalar_mem_powerSpan _ haPoly')
  have hLcenter:roundRestrict L hL.continuous=centerRoundMap n (roundRestrict G₀ hG₀.continuous):=by
    apply ContinuousMap.ext
    intro x
    rw [centerRoundMap_apply]
    rfl
  have hLPoly:roundRestrict L hL.continuous∈powerSpan (zonalLinear n).range:=by
    rw [hLcenter];exact increment_centered_powerSpan hGPoly
  have hMean:roundAverage n (roundRestrict L hL.continuous)=0:=by rw [hLcenter,roundAverage_centerRoundMap]
  have hI' (g:V→ℝ)(hg:Continuous g):Integrable g m:=by
    rw [show m=sphereVolume n from rfl,sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun _ _=>hg.continuousAt
  have hMem(g:V→ℝ)(hg:Continuous g):MemLp g 2 m:=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr (hI' _ (hg.norm.pow 2))
  have hDual(b:V→ℝ)(hb:ContDiff ℝ ∞ b)(hb0:(∫x,b x∂m)=0):
      |∫x,L x*b x∂m|≤A*Real.sqrt (∫x,‖roundGradient b x‖^2∂m):=by
    have hGb:Integrable (fun x=>G₀ x*b x) m:=hI' _ (hG₀.continuous.mul hb.continuous)
    have hLpair:(∫x,L x*b x∂m)=∫x,G₀ x*b x∂m:=by
      change (∫x,(G₀ x-c)*b x∂m)=_
      simp_rw [sub_mul]
      rw [integral_sub hGb ((hI' _ hb.continuous).const_mul c),integral_const_mul,hb0,mul_zero,sub_zero]
    have hAb:Integrable (fun x=>(a x-a (I x))*b x) m:=
      hI' _ ((ha.continuous.sub (ha.continuous.comp I.continuous)).mul hb.continuous)
    let D(x:V):ℝ:=a x-a' x
    have hD:Continuous D:=ha.continuous.sub ha'.continuous
    have hDbI:Integrable (fun x=>D (I x)*b x) m:=hI' _ ((hD.comp I.continuous).mul hb.continuous)
    have hDb:Integrable (fun x=>D x*b x) m:=hI' _ (hD.mul hb.continuous)
    have hDbR:Integrable (fun x=>D x*b (R x)) m:=hI' _ (hD.mul (hb.continuous.comp R.continuous))
    have hPart:(∫x,G₀ x*b x∂m)=(∫x,(a x-a (I x))*b x∂m)+
      ∫x,D (I x)*b x∂m:=by
      rw [←integral_add hAb hDbI]
      apply integral_congr_ae (ae_of_all _ fun x=>by change G₀ x*b x=(a x-a (I x))*b x+D (I x)*b x;dsimp [G₀,D];ring)
    have hExtra:(∫x,D (I x)*b x∂m)=∫x,D x*b (R x)∂m:=by
      have h:=increment_scalar_pullback_pair U hD hb.continuous
      change (∫x,(D x-D (I x))*b x∂m)=∫x,D x*(b x-b (R x))∂m at h
      simp_rw [sub_mul,mul_sub] at h
      rw [integral_sub hDb hDbI,integral_sub hDb hDbR] at h
      linarith only [h]
    have hCS:=abs_integral_inner_le_sq (hMem D hD) (hMem (fun x:V=>b (R x)) (hb.continuous.comp R.continuous))
    change |∫x,⟪D x,b (R x)⟫_ℝ∂m|≤Real.sqrt (∫x,‖D x‖^2∂m)*Real.sqrt (∫x,‖b (R x)‖^2∂m) at hCS
    simp only [Real.inner_apply] at hCS
    have hSq(x:V):‖b (R x)‖^2=(b (R x))^2:=by rw [Real.norm_eq_abs,sq_abs]
    simp_rw [hSq] at hCS
    rw [increment_scalar_rotation_volume_sq U hb.continuous] at hCS
    have hPb:=hPoin b hb hb0
    have hB:Real.sqrt (∫x,(b x)^2∂m)≤Real.sqrt P*Real.sqrt (∫x,‖roundGradient b x‖^2∂m):=
      (Real.sqrt_le_sqrt hPb).trans_eq (Real.sqrt_mul hP.le _)
    have he0:=hCS.trans (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _))
    rw [hLpair,hPart,hExtra]
    refine (abs_add_le _ _).trans (add_le_add (increment_scalar_dual_rotation e u ha.continuous hb) he0 |>.trans_eq ?_)
    dsimp [A]
    ring
  obtain ⟨b,hbEq,hb0,hb1,hb2,hb3⟩:=hInv L hL hLPoly hMean A hA hDual
  exact ⟨b,fun x=>congrArg (fun f:C(S,ℝ)=>f x) hbEq,hb0,hb1,hb2,hb3⟩

end YauGap.Rotation
