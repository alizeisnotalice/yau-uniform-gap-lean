module
public import YauGap.Rotation.AngularGlobalLipTangent
public import YauGap.Rotation.AngularGlobalLipZero
public import YauGap.Rotation.AngularGlobalNormalization
public import YauGap.Limit.ActualCompactLipAngularIdentity

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 3000000

def angularGlobalOrderConstant (n:ℕ):ℝ:=
    2*Real.sqrt 2*((3*(n:ℝ)+3)*2*(2:ℝ)^(n-1)+3*4*(2:ℝ)^(n-1))+
      (n:ℝ)*2*(2:ℝ)^(n-1)

theorem angularGlobalOrderConstant_pos (n:ℕ):0<angularGlobalOrderConstant n:=by unfold angularGlobalOrderConstant;positivity

/-- The actual physical compact identity, with only the true projected
normal error left for simultaneous absorption. All remaining terms are
bounded by actual localized order-one Schur and the exact removed mass. -/
theorem angularGlobal_local_physical_bound {M P:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)(hn:2≤n)
    {A:V→ℝ}{K:ℝ≥0}(hA:LipschitzOnWith K A (unitSphere n))(hAm:Measurable A)
    (hAb:∀x,0≤A x∧A x≤1)(hP:MeasurableSet P)
    (hSupport:∀ᵐ y∂surfaceMeasure M,y∉P→A y=0∧intrinsicTraceGradient M A y=0)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C d κ:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(htsmall:t≤1/2)(hC:0≤C)
    (hd:0<d)(hκ:0≤κ)[IsProbabilityMeasure (shortHaarProbability μ t)]
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal d•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    let m:=sphericalSurfaceMeasure M
    let μM:=ENNReal.ofReal d•surfaceMeasure M
    let weight:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let J:=intrinsicTraceGradient M A
    let T:=actualPoissonH1TN hM hc (by omega : 0<n) (actualLipschitzGraph hM hc A hA)
    let E:=(∫x,‖A x‖^2∂μM)+(∫x,‖J x‖^2∂μM)
    let η:=angularScaleWeightedMeasure m (fun x:S=>A x.val)
    let X:=∫x:S,⟪J x,angularScaleNormalIntegral M c weight t k η x⟫_ℝ∂m
    (d*W)^2*angularScaleSharpIntegral μ ν w t m (fun x:S=>A x) (physicalSurfaceNormal M c)≤
      (d*W)^2*(1/2)*incrementTensorEnergy (shortHaarProbability μ t) T+
      angularGlobalOrderConstant n*C*κ*t*E+(n:ℝ)*C*t^2*(∫x,|A x|∂μM)^2+
      (d*W)^2*2*|X|:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let μM:=ENNReal.ofReal d•surfaceMeasure M
  let weight:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let J:=intrinsicTraceGradient M A
  let T:=actualPoissonH1TN hM hc (by omega : 0<n) (actualLipschitzGraph hM hc A hA)
  let E:=(∫x,‖A x‖^2∂μM)+(∫x,‖J x‖^2∂μM)
  let L:=actualCompactLipTrace M c weight t k A J
  let V₀:=wedgeActualPotential M weight t k A
  let H(x:V):V:=surfaceTangent M x (actualCompactLipTangent M weight t k A J x)
  let N:=angularScaleNormalPhysical M c weight t k A
  let η:=angularScaleWeightedMeasure m (fun x:S=>A x.val)
  let X:=∫x:S,⟪J x,angularScaleNormalIntegral M c weight t k η x⟫_ℝ∂m
  have hW:0<W:=roundVolume_mass_pos n
  have hSd:0<(d*W)^2:=sq_pos_of_pos (mul_pos hd hW)
  have hAc:ContinuousOn A M:=hA.continuousOn.mono hM.2.2.1
  have hJm:Measurable J:=intrinsicTraceGradient_measurable hM A
  obtain ⟨F⟩:=actualProduct_scalar_data_sphere hM hc A hA
  have hJBound:∀ᵐ x∂surfaceMeasure M,‖J x‖≤F.B:=by
    filter_upwards [F.trace_limit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx hxM
    exact le_of_tendsto hx.norm (Eventually.of_forall fun j=>F.trace_bound j x hxM)
  obtain ⟨hTi,hTb⟩:=angularGlobal_lip_tangent_pair hM hn hd (sphericalRadialAreaRatio_pos n) ht B.t_pi
    hC hκ B.radial_integrable B.size hAc hAm hJm F.nonneg hJBound
    (fun x hx=>angularGlobal_intrinsic_projected hM hx A) hP hSupport hRow
  have hZi:=angularGlobal_lip_zero_pair hM hn hd (sphericalRadialAreaRatio_pos n) ht B.t_pi
    hC hκ B.radial_integrable B.size hAc hAm hP (hSupport.mono fun x hx hp=>(hx hp).1)
    (fun x s hs hst=>hRow x s hs (hst.trans (by linarith)))
  have hJlp:MemLp J 2 (surfaceMeasure M):=by
    letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
    exact (memLp_const F.B).mono' hJm.aestronglyMeasurable (hJBound.mono fun x hx=>hx)
  have hKd(l:ℝ)(hl:l∈Ioo 0 t):|deriv (radialCompactGreen n weight t k) l|≤C/l^n:=
    (B.deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC (edgeWeight_le_one n (div_nonneg hl.1.le ht.le))) (pow_nonneg hl.1.le _))
  obtain ⟨Z,Z₀,_,_,_,hL, _⟩:=actualCompactLip_graph_limit hM hc hn (sphericalRadialAreaRatio_pos n)
    ht B.t_pi hC hC B.radial_integrable B.size hKd F
  have hLlp:MemLp L 2 (surfaceMeasure M):=MemLp.ae_eq hL (Lp.memLp _)
  have hLi:Integrable (fun x=>⟪J x,L x⟫_ℝ) (surfaceMeasure M):=increment_memLp_inner_integrable hJlp hLlp
  have hHi:Integrable (fun x=>⟪J x,H x⟫_ℝ) (surfaceMeasure M):=by
    change Integrable (fun x=>⟪J x,d•H x⟫_ℝ) μM at hTi
    simp only [real_inner_smul_right] at hTi
    have h:=hTi.const_mul d⁻¹
    simp_rw [←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul] at h
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp h
  have hNi:Integrable (fun x=>⟪J x,N x⟫_ℝ) (surfaceMeasure M):=by
    apply (hLi.add hHi).congr
    exact ae_of_all _ fun x=>by
      change ⟪J x,L x⟫_ℝ+⟪J x,H x⟫_ℝ=_
      dsimp only [L,H,N,actualCompactLipTrace,angularScaleNormalPhysical]
      rw [inner_add_right,inner_neg_right]
      ring
  have hLsplit:(∫x,⟪J x,L x⟫_ℝ∂surfaceMeasure M)=
      -(∫x,⟪J x,H x⟫_ℝ∂surfaceMeasure M)+(∫x,⟪J x,N x⟫_ℝ∂surfaceMeasure M):=by
    have hNeg:Integrable (fun x=>-⟪J x,H x⟫_ℝ) (surfaceMeasure M):=hHi.neg
    rw [←integral_neg,←integral_add hNeg hNi]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      dsimp only [L,H,N,actualCompactLipTrace,angularScaleNormalPhysical]
      rw [inner_add_right,inner_neg_right]
  have hX:X=W⁻¹^2*(∫x,⟪J x,N x⟫_ℝ∂surfaceMeasure M):=
    angularScale_normalPair_physical hM c weight t k A hAm (fun x=>(hAb x).1) J
  have hTphys:(d*W)^2*W⁻¹^2*|∫x,⟪J x,H x⟫_ℝ∂surfaceMeasure M|≤
      Real.sqrt 2*((3*(n:ℝ)+3)*2*(2:ℝ)^(n-1)+3*4*(2:ℝ)^(n-1))*C*κ*t*E:=by
    change |∫x,⟪J x,d•H x⟫_ℝ∂μM|≤_ at hTb
    simp only [real_inner_smul_right,integral_const_mul,μM,integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul,
      abs_mul,abs_of_pos hd] at hTb
    have hEq:(d*W)^2*W⁻¹^2=d*d:=by field_simp [hW.ne'] <;> ring
    rw [hEq, mul_assoc]
    dsimp only [E,μM]
    simp only [integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul]
    exact hTb
  have hZphys:(d*W)^2*W⁻¹^2*|∫x,A x*V₀ x∂surfaceMeasure M|≤
      2*(2:ℝ)^(n-1)*C*κ*t*(∫x,‖A x‖^2∂μM):=by
    change |∫x,A x*(d*V₀ x)∂μM|≤_ at hZi
    have hEq:(fun x=>A x*(d*V₀ x))=fun x=>d*(A x*V₀ x):=by funext x;ring
    rw [hEq,integral_const_mul] at hZi
    simp only [μM,integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul,abs_mul,abs_of_pos hd] at hZi
    rw [show (d*W)^2*W⁻¹^2=d*d by field_simp [hW.ne'] <;> ring,mul_assoc]
    dsimp only [μM]
    simp only [integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul]
    exact hZi
  obtain ⟨ε,hε,hId⟩:=actualCompactLip_angular_identity hM hc hn hA hw haw B ht htsmall hC
  change |ε|≤(n:ℝ)*C*t^2*W⁻¹^2*(∫x,|A x|∂surfaceMeasure M)^2 at hε
  have heMass:(∫x,|A x|∂μM)=d*(∫x,|A x|∂surfaceMeasure M):=by
    rw [show μM=ENNReal.ofReal d•surfaceMeasure M from rfl,integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul]
  have hErr:(d*W)^2*|ε|≤(n:ℝ)*C*t^2*(∫x,|A x|∂μM)^2:=by
    refine (mul_le_mul_of_nonneg_left hε hSd.le).trans_eq ?_
    rw [heMass]
    field_simp [hW.ne'] <;> ring
  have hE0:0≤∫x,‖J x‖^2∂μM:=integral_nonneg fun _=>sq_nonneg _
  have hEg:(∫x,‖A x‖^2∂μM)≤E:=le_add_of_nonneg_right hE0
  have hZb:=hZphys.trans (mul_le_mul_of_nonneg_left hEg (by positivity))
  change angularScaleSharpIntegral μ ν w t m (fun x:S=>A x) (physicalSurfaceNormal M c)=
    (1/2:ℝ)*incrementTensorEnergy (shortHaarProbability μ t) T-2*W⁻¹^2*(∫x,⟪J x,L x⟫_ℝ∂surfaceMeasure M)+
    (n:ℝ)*W⁻¹^2*(∫x,A x*V₀ x∂surfaceMeasure M)+ε at hId
  rw [hLsplit] at hId
  have hId':(d*W)^2*angularScaleSharpIntegral μ ν w t m (fun x:S=>A x) (physicalSurfaceNormal M c)=
      (d*W)^2*(1/2)*incrementTensorEnergy (shortHaarProbability μ t) T+
      2*((d*W)^2*W⁻¹^2)*(∫x,⟪J x,H x⟫_ℝ∂surfaceMeasure M)-
      (d*W)^2*2*X+(n:ℝ)*((d*W)^2*W⁻¹^2)*(∫x,A x*V₀ x∂surfaceMeasure M)+(d*W)^2*ε:=by
    rw [hId,hX]
    ring
  rw [hId']
  have hTa:=mul_le_mul_of_nonneg_left (le_abs_self (∫x,⟪J x,H x⟫_ℝ∂surfaceMeasure M)) (show 0≤(d*W)^2*W⁻¹^2 by positivity)
  have hZa:=mul_le_mul_of_nonneg_left (le_abs_self (∫x,A x*V₀ x∂surfaceMeasure M)) (show 0≤(d*W)^2*W⁻¹^2 by positivity)
  have hXa:=mul_le_mul_of_nonneg_left (neg_le_abs X) (show 0≤(d*W)^2*2 by positivity)
  have hEa:=mul_le_mul_of_nonneg_left (le_abs_self ε) hSd.le
  unfold angularGlobalOrderConstant
  nlinarith only [hTphys,hZb,hErr,hTa,hZa,hXa,hEa,
    mul_le_mul_of_nonneg_left (hZa.trans hZb) (Nat.cast_nonneg n : (0:ℝ)≤n)]

end YauGap.Rotation
