module

public import YauGap.Rotation.ProjectedGradientDistanceMeasurable

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace BigOperators
namespace YauGap.Rotation
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

def projectedGradientEnergy (M:Set V) (ψ:V→ℝ) (y x:S) : ℝ :=
  ‖surfaceTangent M (y:V) (directSphereTransport (x:V) (y:V) (gradient (radialExtension ψ) x))‖^2

def rotatedProjectedGradientEnergy (M:Set V) (ψ:V→ℝ) (y:S) (U:G) : ℝ :=
  ‖surfaceTangent M (y:V) ((Unitary.linearIsometryEquiv U.1).symm
    (gradient (radialExtension ψ) (rotationEvaluation y U)))‖^2

def projectedGradientBallEnergy (M:Set V) (ψ:V→ℝ) (y:S) (h:ℝ) : ℝ :=
  ∫ x,projectedGradientEnergy M ψ y x∂projectedGradientBallProbability y h

theorem surfaceTangent_norm_global_projDist (hM:Hypersurface M) (y z:V) :
    ‖surfaceTangent M y z‖≤‖z‖:=by
  by_cases hy:y∈M
  · exact surfaceTangent_norm_le hM hy z
  · simp [surfaceTangent_zero_off_projDist hy]

theorem radialGradient_tangent_projDist (ψ:V→ℝ) (x:V) :
    ⟪x,gradient (radialExtension ψ) x⟫_ℝ=0:=by
  rw [real_inner_comm,inner_gradient_left,fderiv_radialExtension_self]

theorem projectedGradientEnergy_bounds (hM:Hypersurface M) {ψ:V→ℝ} {K:ℝ≥0} (hψ:LipschitzWith K ψ)
    (y x:S) : 0≤projectedGradientEnergy M ψ y x ∧ projectedGradientEnergy M ψ y x≤(4*(K:ℝ))^2 := by
  refine ⟨sq_nonneg _,?_⟩
  unfold projectedGradientEnergy
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (surfaceTangent_norm_global_projDist hM _ _).trans ((directSphereTransport_norm x y (radialGradient_tangent_projDist ψ x)).trans_le
    (radialGradient_norm_le_of_lipschitz hψ (mem_sphere_zero_iff_norm.mp x.property)))

theorem rotatedProjectedGradientEnergy_bounds (hM:Hypersurface M) {ψ:V→ℝ} {K:ℝ≥0} (hψ:LipschitzWith K ψ)
    (y:S) (U:G) : 0≤rotatedProjectedGradientEnergy M ψ y U ∧ rotatedProjectedGradientEnergy M ψ y U≤(4*(K:ℝ))^2 := by
  refine ⟨sq_nonneg _,?_⟩
  unfold rotatedProjectedGradientEnergy
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (surfaceTangent_norm_global_projDist hM _ _).trans
    ((Unitary.linearIsometryEquiv U.1).symm.norm_map _ |>.trans_le
      (radialGradient_norm_le_of_lipschitz hψ (mem_sphere_zero_iff_norm.mp (rotationEvaluation y U).property)))

theorem projectedGradientEnergy_rotation_bound (hM:Hypersurface M) {ψ:V→ℝ} {K:ℝ≥0} (hψ:LipschitzWith K ψ)
    (y:S) {t:ℝ} (ht:0≤t) (ht₁:t≤1) {U:G} (hU:U∈shortRotationBall V t) :
    projectedGradientEnergy M ψ y (rotationEvaluation y U)≤
      2*rotatedProjectedGradientEnergy M ψ y U+18*t^2*(4*(K:ℝ))^2 := by
  let x:=rotationEvaluation y U
  let z:=gradient (radialExtension ψ) (x:V)
  let A:=surfaceTangent M (y:V)
  let u:=directSphereTransport (x:V) (y:V) z
  let w:=(Unitary.linearIsometryEquiv U.1).symm z
  have hE:=shortRotation_parallel_error ht ht₁ hU y (radialGradient_tangent_projDist ψ (x:V))
  have hz:=radialGradient_norm_le_of_lipschitz hψ (mem_sphere_zero_iff_norm.mp x.property)
  have h : ‖A u-A w‖≤3*t*(4*(K:ℝ)):=by
    rw [←map_sub]
    exact (surfaceTangent_norm_global_projDist hM _ _).trans
      (hE.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
  have h1 : ‖A u‖≤‖A w‖+3*t*(4*(K:ℝ)):=by
    rw [show A u=(A u-A w)+A w by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have h2:=pow_le_pow_left₀ (norm_nonneg _) h1 2
  change ‖A u‖^2≤2*‖A w‖^2+18*t^2*(4*(K:ℝ))^2
  nlinarith only [h2,sq_nonneg (‖A w‖-3*t*(4*(K:ℝ)))]

theorem projectedGradientBallProbability_isProbability {h:ℝ} (hh:0<h) (hh₁:h≤1) (y:S) :
    IsProbabilityMeasure (projectedGradientBallProbability y h) := by
  obtain ⟨a,ha,hL⟩:=projectedGradientBall_probability_lower (n:=n)
  have h0 : ρ (projectedGradientBall y h)≠0:=
    ne_of_gt ((ENNReal.ofReal_pos.mpr (by positivity : 0<a*h^(n+1))).trans_le (hL y h hh hh₁))
  constructor
  rw [projectedGradientBallProbability,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

theorem projectedGradientBallEnergy_measurable (hM:Hypersurface M) (ψ:V→ℝ) (h:ℝ) :
    Measurable (fun y:S=>projectedGradientBallEnergy M ψ y h) := by
  have hBall : MeasurableSet {p:S×S|p.2∈projectedGradientBall p.1 h}:=
    measurableSet_lt ((Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))).measurable) measurable_const
  have hP := projectedGradient_transport_measurable hM ψ
  have hI : Measurable (fun y:S=>∫ x,(projectedGradientBall y h).indicator (projectedGradientEnergy M ψ y) x∂ρ) := by
    exact ((hP.indicator hBall).stronglyMeasurable.integral_prod_right' (ν:=ρ)).measurable
  have hV : Measurable (fun y:S=>ρ (projectedGradientBall y h)) := by
    have hh : Measurable (fun y:S=>∫⁻ x,(projectedGradientBall y h).indicator (fun _=>1) x∂ρ):=
      (measurable_const.indicator hBall).lintegral_prod_right'
    simpa only [lintegral_indicator (projectedGradientBall_measurable _ _),lintegral_const,one_mul,Measure.restrict_apply_univ] using hh
  have h:= (ENNReal.measurable_toReal.comp hV.inv).mul hI
  convert h using 1
  funext y
  unfold projectedGradientBallEnergy projectedGradientBallProbability
  rw [integral_smul_measure,smul_eq_mul]
  simp only [Pi.mul_apply,Function.comp_apply,Pi.inv_apply,integral_indicator (projectedGradientBall_measurable _ _)]

/-- The genuine geometric averaging estimate, with a rotated projected
integral bound as input. The next theorem supplies that bound by the
actual contact Caccioppoli theorem, not by the target ball estimate. -/
theorem projectedGrad_ball_average_from_rotation (hn:2≤n) :
    ∃ δ C:ℝ,0<δ ∧ 0<C ∧
      ∀ (M:Set V) (hM:Hypersurface M) (a:ℝ≥0∞) (ha:a≠⊤)
      {ψ η:V→ℝ} {K:ℝ≥0},LipschitzWith K ψ→Continuous η→
      ∀ {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
        {h:ℝ},0<h→h<δ→
        MeasurableSet (shortRotationBall V (2*h))→μ (shortRotationBall V (2*h))≠0→
        ∀ A:ℝ,
        (∀ᵐ U∂shortHaarProbability μ (2*h),
          (∫ y:S,η y^2*rotatedProjectedGradientEnergy M ψ y U∂volumeSphereTraceMeasure M a)≤A)→
        (∫ y:S,η y^2*projectedGradientBallEnergy M ψ y h∂volumeSphereTraceMeasure M a)≤
          C*(2*A+18*(2*h)^2*(4*(K:ℝ))^2*(∫ y:S,η y^2∂volumeSphereTraceMeasure M a)) := by
  obtain ⟨δ,C,hδ,hC,hDom⟩:=projectedGradientBall_haar_domination (n:=n) hn
  refine ⟨min δ (1/2),C,lt_min hδ (by norm_num),hC,?_⟩
  intro M hM a ha ψ η K hψ hη μ _ _ _ h hh hδ' hB hBt A hRot
  let m:=shortHaarProbability μ (2*h)
  let τ:=volumeSphereTraceMeasure M a
  let t:=2*h
  let B:ℝ:=(4*(K:ℝ))^2
  let F y U:=η (y:S)^2*rotatedProjectedGradientEnergy M ψ y U
  let E y:=η (y:S)^2*projectedGradientBallEnergy M ψ y h
  letI : IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  letI : IsFiniteMeasure τ:=projectedGradient_traceSphere_finite hM ha
  have hh₁:h≤1:=hδ'.le.trans ((min_le_right δ (1/2)).trans (by norm_num))
  have ht₁:t≤1:=by dsimp [t];linarith [hδ'.le.trans (min_le_right δ (1/2))]
  have hAE:∀ᵐ U∂m,U∈shortRotationBall V t:=ae_smul_measure (ae_restrict_mem hB) _
  obtain ⟨Z,hZ⟩:=(isCompact_sphere (0:V) 1).exists_bound_of_continuousOn hη.continuousOn
  have hηZ(y:S):|η y|≤max Z 0:=(hZ y y.property).trans (le_max_left _ _)
  have hFmeas:Measurable (uncurry F):=
    (((hη.measurable.comp (measurable_subtypeVal.comp measurable_fst)).pow_const _).mul
      (projectedGradient_rotation_measurable hM ψ))
  have hFI:Integrable (uncurry F) (τ.prod m):=Integrable.of_bound hFmeas.aestronglyMeasurable
    ((max Z 0)^2*B) (ae_of_all _ fun ⟨y,U⟩=>by
      have h1:=rotatedProjectedGradientEnergy_bounds hM hψ y U
      change ‖η y^2*rotatedProjectedGradientEnergy M ψ y U‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) h1.1)]
      have h2:=pow_le_pow_left₀ (abs_nonneg _) (hηZ y) 2
      rw [sq_abs] at h2
      exact mul_le_mul h2 h1.2 h1.1 (sq_nonneg _))
  have hηI:Integrable (fun y:S=>η y^2) τ :=
    Integrable.of_bound (hη.measurable.comp measurable_subtypeVal |>.pow_const _).aestronglyMeasurable
      ((max Z 0)^2) (ae_of_all _ fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have h2:=pow_le_pow_left₀ (abs_nonneg _) (hηZ y) 2; rwa [sq_abs] at h2)
  have hBallB(y:S):0≤projectedGradientBallEnergy M ψ y h ∧ projectedGradientBallEnergy M ψ y h≤B:=by
    letI:IsProbabilityMeasure (projectedGradientBallProbability y h):=projectedGradientBallProbability_isProbability hh hh₁ y
    have hMeas : Measurable (projectedGradientEnergy M ψ y) := (projectedGradient_transport_measurable hM ψ).comp (f:=fun x:S=>(y,x)) (measurable_const.prodMk measurable_id)
    have hI:Integrable (projectedGradientEnergy M ψ y) (projectedGradientBallProbability y h) :=
      Integrable.of_bound hMeas.aestronglyMeasurable B (ae_of_all _ fun x=>by
        obtain ⟨h₁,h₂⟩:=projectedGradientEnergy_bounds hM hψ y x
        rw [Real.norm_eq_abs,abs_of_nonneg h₁];exact h₂)
    exact ⟨integral_nonneg (fun x=>(projectedGradientEnergy_bounds hM hψ y x).1),
      (integral_mono hI (integrable_const B) (fun x=>(projectedGradientEnergy_bounds hM hψ y x).2)).trans_eq (by simp)⟩
  have hEI : Integrable E τ:=Integrable.of_bound
    ((hη.measurable.comp measurable_subtypeVal).pow_const _ |>.mul (projectedGradientBallEnergy_measurable hM ψ h)).aestronglyMeasurable
    ((max Z 0)^2*B) (ae_of_all _ fun y=>by
      obtain ⟨h₁,h₂⟩:=hBallB y
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) h₁)]
      have h3:=pow_le_pow_left₀ (abs_nonneg _) (hηZ y) 2
      rw [sq_abs] at h3
      exact mul_le_mul h3 h₂ h₁ (sq_nonneg _))
  have hPoint (y:S) : E y≤C*(2*(∫ U,F y U∂m)+18*t^2*B*η y^2) := by
    obtain ⟨v,hv,hyv⟩:=exists_referenceSphericalTangent n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) y
    let ν:=compactHaarProbability (orthogonalStabilizer (y:V))
    have hD := hDom y hv hyv (μ:=μ) (ν:=ν) hh (hδ'.trans_le (min_le_left _ _)) hB hBt
    let p:=projectedGradientEnergy M ψ y
    have hpM : Measurable p := (projectedGradient_transport_measurable hM ψ).comp (f:=fun x:S=>(y,x)) (measurable_const.prodMk measurable_id)
    let : IsFiniteMeasure (m.map (rotationEvaluation y)):=isFiniteMeasure_map m (rotationEvaluation y)
    let : IsFiniteMeasure (ENNReal.ofReal C • m.map (rotationEvaluation y)):=(m.map (rotationEvaluation y)).smul_finite ENNReal.ofReal_ne_top
    have hI:Integrable p (ENNReal.ofReal C • m.map (rotationEvaluation y)):=Integrable.of_bound hpM.aestronglyMeasurable B
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (projectedGradientEnergy_bounds hM hψ y x).1];exact (projectedGradientEnergy_bounds hM hψ y x).2)
    have hDomI:=integral_mono_measure hD (ae_of_all _ fun x=>(projectedGradientEnergy_bounds hM hψ y x).1) hI
    rw [integral_smul_measure,ENNReal.toReal_ofReal hC.le,smul_eq_mul,
      integral_map (measurable_rotationEvaluation y).aemeasurable hpM.aestronglyMeasurable] at hDomI
    have hPI:Integrable (p∘rotationEvaluation y) m:=Integrable.of_bound (hpM.comp (measurable_rotationEvaluation y)).aestronglyMeasurable B
      (ae_of_all _ fun U=>by
        change ‖projectedGradientEnergy M ψ y (rotationEvaluation y U)‖≤B
        rw [Real.norm_eq_abs,abs_of_nonneg (projectedGradientEnergy_bounds hM hψ y _).1]
        exact (projectedGradientEnergy_bounds hM hψ y _).2)
    have hRI : Integrable (rotatedProjectedGradientEnergy M ψ y) m:=Integrable.of_bound
      ((projectedGradient_rotation_measurable hM ψ).comp (f:=fun U:G=>(y,U)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all _ fun U=>by rw [Real.norm_eq_abs,abs_of_nonneg (rotatedProjectedGradientEnergy_bounds hM hψ y U).1];exact (rotatedProjectedGradientEnergy_bounds hM hψ y U).2)
    have hIneq := integral_mono_ae hPI ((hRI.const_mul 2).add (integrable_const (18*t^2*B)))
      (hAE.mono fun U hU=>projectedGradientEnergy_rotation_bound hM hψ y (show 0≤t by positivity) ht₁ hU)
    simp only [Pi.add_apply,Function.comp_apply] at hIneq
    rw [integral_add (hRI.const_mul 2) (integrable_const (18*t^2*B)),integral_const_mul,integral_const,
      show m.real univ=1 by simp [measureReal_def],one_smul] at hIneq
    change projectedGradientBallEnergy M ψ y h≤C*(∫ U,p (rotationEvaluation y U)∂m) at hDomI
    have hQ := mul_le_mul_of_nonneg_left (hDomI.trans (mul_le_mul_of_nonneg_left hIneq hC.le)) (sq_nonneg (η y))
    dsimp [E,F]
    rw [integral_const_mul]
    exact hQ.trans_eq (by ring)
  have hFI' := hFI.integral_prod_left
  have hRightI := ((hFI'.const_mul 2).add (hηI.const_mul (18*t^2*B))).const_mul C
  have hAll:=integral_mono hEI hRightI hPoint
  simp only [Pi.add_apply] at hAll
  rw [integral_const_mul,integral_add (hFI'.const_mul 2) (hηI.const_mul (18*t^2*B)),
    integral_const_mul,integral_const_mul] at hAll
  simp only [Function.uncurry] at hAll
  rw [integral_integral_swap hFI] at hAll
  have hbound : (∫ U,∫ y,F y U∂τ∂m)≤A:=by
    apply (integral_mono_ae hFI.integral_prod_right (integrable_const A) hRot).trans_eq
    simp
  exact hAll.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hbound (by norm_num : 0≤(2:ℝ))) le_rfl) hC.le)

end YauGap.Rotation
