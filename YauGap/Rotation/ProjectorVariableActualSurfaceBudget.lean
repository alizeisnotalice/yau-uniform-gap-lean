module

public import YauGap.Rotation.ProjectorVariableActualResidual
public import YauGap.Normalization.ExceptionalBandPair
public import YauGap.Rotation.ProjectorBudget

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Spectral YauGap.Resolvent YauGap.Intrinsic

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual scaled physical surface test ψf has controlled zeroth and
intrinsic first-order energy from the discarded patch sizes and local bounds. -/
theorem projectorVariable_surface_budget {M:Set V} (hM:Hypersurface M)
    {κ:ℝ} (hκ:0<κ) {f ψ:V→ℝ} (hf:ContDiff ℝ ∞ f) (hψ:ContDiff ℝ ∞ ψ)
    {ι:Type*} (I:Finset ι) (S:ι→Set V) (r:ι→ℝ) {B D:ℝ} (hB:0≤B) (hD:0≤D)
    (hS:∀j∈I,MeasurableSet (S j)) (hr:∀j∈I,0<r j)
    (hRange:∀q,ψ q∈Icc (0:ℝ) 1)
    (hSupport:tsupport ψ⊆⋃ j∈I,S j)
    (hF:∀q∈M, q∈⋃ j∈I,S j→|f q|≤B)
    (hCut:∀j∈I,∀q∈S j,‖fderiv ℝ ψ q‖≤D/r j) :
    let μ:=ENNReal.ofReal κ•surfaceMeasure M
    let U:=⋃ j∈I,S j
    (∫ q,ψ q*f q^2∂μ)≤B^2*∑ j∈I,μ.real (S j) ∧
    κ*dirichletEnergy M (fun q=>ψ q*f q)≤
      2*(∫ q in U,‖surfaceGradient M f q‖^2∂μ)+
        2*B^2*D^2*∑ j∈I,μ.real (S j)/(r j)^2 := by
  classical
  let μ:=ENNReal.ofReal κ•surfaceMeasure M
  let U:=⋃ j∈I,S j
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hUM:MeasurableSet U:=Finset.measurableSet_biUnion I hS
  have hμ:∀ᵐ q∂μ,q∈M:=by
    exact Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  have hF0:Integrable (fun q=>ψ q*f q^2) μ:=
    exceptional_integrable hM ((hψ.continuous.mul (hf.continuous.pow 2)).continuousOn) κ
  have hF1:Integrable (fun q=>‖surfaceGradient M f q‖^2) μ:=
    (exceptional_gradient_memLp hM hf κ).integrable_norm_pow (by decide)
  have hTest:Integrable (fun q=>‖surfaceGradient M (fun q=>ψ q*f q) q‖^2) μ:=
    (exceptional_gradient_memLp hM (hψ.mul hf) κ).integrable_norm_pow (by decide)
  have hF2:Integrable (U.indicator (fun _ :V=>B^2)) μ:=(integrable_const _).indicator hUM
  constructor
  · calc
      _≤∫ q,U.indicator (fun _ :V=>B^2) q∂μ:=by
        apply integral_mono_ae hF0 hF2
        filter_upwards [hμ] with q hq
        by_cases hqU:q∈U
        · rw [indicator_of_mem hqU]
          have hB':f q^2≤B^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF q hq hqU) 2
          exact (mul_le_of_le_one_left (sq_nonneg _) (hRange q).2).trans hB'
        · rw [indicator_of_notMem hqU,image_eq_zero_of_notMem_tsupport (fun h=>hqU (hSupport h)),zero_mul]
      _=B^2*μ.real U:=by rw [integral_indicator hUM,setIntegral_const,smul_eq_mul,mul_comm]
      _≤_:=mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le I S) (sq_nonneg _)
  · let w j:=2*B^2*D^2/(r j)^2
    let g q:=2*U.indicator (fun q=>‖surfaceGradient M f q‖^2) q+∑ j∈I,(S j).indicator (fun _ :V=>w j) q
    have hw (j:ι) (q:V):0≤(S j).indicator (fun _ :V=>w j) q:=
      indicator_nonneg (fun _ _=>by dsimp [w];positivity) q
    have hwI j (hj:j∈I):Integrable ((S j).indicator (fun _ :V=>w j)) μ:=
      (integrable_const _).indicator (hS j hj)
    have hg:Integrable g μ:=((hF1.indicator hUM).const_mul _).add (integrable_finsetSum I hwI)
    have hpt:∀ᵐ q∂μ,‖surfaceGradient M (fun q=>ψ q*f q) q‖^2≤g q:=by
      filter_upwards [hμ] with q hq
      rw [exceptional_surfaceGradient_mul (hψ.differentiable (by simp) q) (hf.differentiable (by simp) q)]
      by_cases hqU:q∈U
      · obtain ⟨j,hj,hqj⟩:=mem_iUnion₂.mp hqU
        have hψN:‖ψ q‖≤1:=by rw [Real.norm_eq_abs,abs_of_nonneg (hRange q).1]; exact (hRange q).2
        have hGrad : ‖surfaceGradient M ψ q‖≤D/r j:=by
          refine (surfaceTangent_norm_le hM hq (gradient ψ q)).trans ?_
          change ‖(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ ψ q)‖≤_
          rw [LinearIsometryEquiv.norm_map]
          exact hCut j hj q hqj
        have h1:‖ψ q•surfaceGradient M f q‖≤‖surfaceGradient M f q‖:=by
          rw [norm_smul];exact mul_le_of_le_one_left (norm_nonneg _) hψN
        have h2:‖f q•surfaceGradient M ψ q‖≤B*(D/r j):=by
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul (hF q hq hqU) hGrad (norm_nonneg _) hB
        have ht:=pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h1 h2)) 2
        have hsq:‖ψ q•surfaceGradient M f q+f q•surfaceGradient M ψ q‖^2≤
            2*‖surfaceGradient M f q‖^2+w j:=by
          dsimp [w]
          rw [show 2*B^2*D^2/(r j)^2 = 2*(B*(D/r j))^2 from by ring]
          nlinarith only [ht,sq_nonneg (‖surfaceGradient M f q‖-B*(D/r j))]
        exact hsq.trans (by
          dsimp [g]
          rw [indicator_of_mem hqU,←show (S j).indicator (fun _ :V=>w j) q=w j from indicator_of_mem hqj _]
          exact add_le_add_right (Finset.single_le_sum (fun k _=>hw k q) hj) _)
      · have hOff:q∉tsupport ψ:=fun h=>hqU (hSupport h)
        have hz:ψ q=0:=image_eq_zero_of_notMem_tsupport hOff
        have hg0:surfaceGradient M ψ q=0:=by unfold surfaceGradient gradient;rw [fderiv_of_notMem_tsupport ℝ hOff,map_zero,map_zero]
        rw [hz,hg0,zero_smul,smul_zero,add_zero,norm_zero]
        have hnon:0≤g q:=by dsimp [g];rw [indicator_of_notMem hqU, mul_zero,zero_add];exact Finset.sum_nonneg fun j _=>hw j q
        simpa using hnon
    have hInt:=integral_mono_ae hTest hg hpt
    have hK:κ*dirichletEnergy M (fun q=>ψ q*f q)=∫ q,‖surfaceGradient M (fun q=>ψ q*f q) q‖^2∂μ:=by
      unfold μ dirichletEnergy
      rw [integral_smul_measure,ENNReal.toReal_ofReal hκ.le,smul_eq_mul]
    rw [hK]
    refine hInt.trans_eq ?_
    unfold g
    rw [integral_add ((hF1.indicator hUM).const_mul _) (integrable_finsetSum I hwI),
      integral_const_mul,integral_indicator hUM,integral_finsetSum I hwI,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_indicator (hS j hj),setIntegral_const,smul_eq_mul]
    dsimp [w]
    ring

end YauGap.Rotation
