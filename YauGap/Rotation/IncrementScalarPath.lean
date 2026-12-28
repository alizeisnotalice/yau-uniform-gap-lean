module
public import YauGap.Rotation.IncrementScalarPathPoint
public import YauGap.Rotation.ExponentialPoissonScalarDistribution
public import YauGap.Rotation.ExponentialGroupBall

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure NormedSpace YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace Interval ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "G" => orthogonalStabilizer (0:V)
set_option maxHeartbeats 4000000

/-- Actual rotation increment for a smooth scalar, measured on the
same invariant sphere probability. No chart Jacobian or Euclidean
translation surrogate enters the estimate. -/
theorem increment_scalar_rotation_path
    (e:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates e (0:V))
    {f:V→ℝ}(hf:ContDiff ℝ ∞ f):
    (∫x:S,‖f (rotationEvaluation x (stabilizerExp e 0 u))-f x‖^2∂ρ)≤
      ‖u‖^2*(∫x:S,‖roundGradient f x‖^2∂ρ):=by
  let A:=stabilizerOperator e (0:V) u
  let W(s:ℝ):G:=stabilizerExp e 0 (s•u)
  let B(x:S)(s:ℝ):S:=rotationEvaluation x (W s)
  let D(x:S)(s:ℝ):V:=roundGradient f (B x s)
  let m:Measure ℝ:=volume.restrict (Ioc 0 1)
  letI:IsProbabilityMeasure m:=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]⟩
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hW:Continuous W:=(continuous_stabilizerExp e (0:V)).comp (continuous_id.smul continuous_const)
  have hB:Continuous (fun p:S×ℝ=>B p.1 p.2):=continuous_rotation_eval_joint.comp
    ((hW.comp continuous_snd).prodMk continuous_fst)
  have hGrad:Continuous (roundGradient f):=
    (contDiff_iff_contDiffAt.mpr (fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt) :
      ContDiff ℝ ∞ (roundGradient f)).continuous
  -- The direct global projected gradient is smooth (only radial
  -- extensions, not this polynomial projection, need exclude zero).
  have hD:Continuous (fun p:S×ℝ=>D p.1 p.2):=hGrad.comp (continuous_subtypeVal.comp hB)
  have hBound:‖A‖≤‖u‖:=norm_stabilizerOperator_le e 0 u
  have hSub(x:S)(s:ℝ):((B x s):V)=exp (s•A) x:=by
    change exp (stabilizerOperator e 0 (s•u)) (x:V)=_
    rw [map_smul]
  have hPoint(x:S):‖f (B x 1)-f (B x 0)‖^2≤‖u‖^2*(∫s,‖D x s‖^2∂m):=by
    have hγ(s:ℝ):HasDerivAt (fun a:ℝ=>(B x a:V)) (A (B x s)) s:=by
      simp_rw [hSub]
      exact hasDerivAt_skew_exp_apply A x s
    have hv:Continuous (fun s:ℝ=>A (B x s:V)):=A.continuous.comp
      (continuous_iff_continuousAt.mpr fun s=>(hγ s).continuousAt)
    have hTan(s:ℝ):⟪(B x s:V),A (B x s)⟫_ℝ=0:=by
      have h:=skew_inner (stabilizerOperator_skew e 0 u) (B x s:V) (B x s:V)
      change ⟪A (B x s:V),(B x s:V)⟫_ℝ= -⟪(B x s:V),A (B x s)⟫_ℝ at h
      rw [real_inner_comm (A (B x s:V)) (B x s:V)] at h ⊢
      linarith only [h]
    have hVel(s:ℝ):‖A (B x s:V)‖≤‖u‖:=by
      have h:=A.le_opNorm (B x s:V)
      rw [mem_sphere_zero_iff_norm.mp (B x s).property,mul_one] at h
      exact h.trans hBound
    exact increment_scalar_curve_point hf hγ hv (norm_nonneg u) hVel hTan
  have hC:Continuous (fun x:S=>‖roundGradient f x‖^2):=(hGrad.comp continuous_subtypeVal).norm.pow 2
  have hI:Integrable (fun x:S=>‖roundGradient f x‖^2) ρ:=hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hShiftEq(s:ℝ):(∫x:S,‖D x s‖^2∂ρ)=∫x:S,‖roundGradient f x‖^2∂ρ:=by
    have hP:=measurePreserving_rotationProbability (W s)
    exact ((integral_map (μ:=ρ) hP.measurable.aemeasurable hC.aestronglyMeasurable).symm).trans (by rw [hP.map_eq])
  have hgm:AEStronglyMeasurable (fun p:S×ℝ=>‖D p.1 p.2‖^2) ((ρ).prod m):=(hD.norm.pow 2).aestronglyMeasurable
  have hProd:Integrable (fun p:S×ℝ=>‖D p.1 p.2‖^2) ((ρ).prod m):=
    (integrable_prod_iff' hgm).mpr ⟨ae_of_all _ fun s=>
      (measurePreserving_rotationProbability (W s)).integrable_comp_of_integrable hI,by
        have he:(fun s:ℝ=>∫x:S,‖(‖D x s‖^2:ℝ)‖∂ρ)=fun s:ℝ=>∫x:S,‖D x s‖^2∂ρ:=by
          funext s
          exact integral_congr_ae (ae_of_all _ fun x=>Real.norm_of_nonneg (sq_nonneg _))
        change Integrable (fun s:ℝ=>∫x:S,‖(‖D x s‖^2:ℝ)‖∂ρ) m
        rw [he]
        simp_rw [hShiftEq]
        exact integrable_const _⟩
  have hRight:Integrable (fun x:S=>‖u‖^2*(∫s,‖D x s‖^2∂m)) ρ:=hProd.integral_prod_left.const_mul _
  have hLeft:Continuous (fun x:S=>‖f (B x 1)-f (B x 0)‖^2):=
    ((hf.continuous.comp (continuous_subtypeVal.comp (hB.comp (continuous_id.prodMk continuous_const)))).sub
      (hf.continuous.comp (continuous_subtypeVal.comp (hB.comp (continuous_id.prodMk continuous_const))))).norm.pow _
  have hEnd(x:S):B x 1=rotationEvaluation x (stabilizerExp e 0 u)∧B x 0=x:=by
    constructor
    · simp [B,W]
    · apply Subtype.ext
      change stabilizerValue 0 (stabilizerExp e 0 ((0:ℝ)•u)) (x:V)=x
      rw [zero_smul,stabilizerExp_zero]
      rfl
  have hEndEq:(fun x:S=>‖f (rotationEvaluation x (stabilizerExp e 0 u))-f x‖^2)=
      fun x:S=>‖f (B x 1)-f (B x 0)‖^2:=funext fun x=>by rw [(hEnd x).1,(hEnd x).2]
  rw [hEndEq]
  calc
    _≤∫x:S,‖u‖^2*(∫s,‖D x s‖^2∂m)∂ρ:=integral_mono
      (hLeft.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hRight hPoint
    _=‖u‖^2*(∫s,∫x:S,‖D x s‖^2∂ρ∂m):=by rw [integral_const_mul,integral_integral_swap hProd]
    _=_:=by simp only [hShiftEq,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

end YauGap.Rotation
