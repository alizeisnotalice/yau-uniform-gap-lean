module

public import YauGap.Rotation.ProjectorVariableActualPatchPartition
public import YauGap.Limit.PhysicalCoverBudgets
public import YauGap.Rotation.ProjectorVariableActualCutoffJet

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Genuine subordinate pieces of a spherical test have summable actual
zeroth- and first-order energies, not a separate uniform budget per ball. -/
theorem projectorVariable_partition_test_energy {ι:Type*} (I:Finset ι)
    {Y:V→V} (hY:ContDiff ℝ ∞ Y) (χ:ι→V→ℝ) (hχ:∀j,ContDiff ℝ ∞ (χ j))
    (S:ι→Set V) (N:ℕ) {r D:ℝ} (hr:0<r) (hD:0≤D)
    (hS:∀j∈I,MeasurableSet (S j)) (hSupp:∀j∈I,tsupport (χ j)⊆S j)
    (hN:∀q∈unitSphere n,(I.filter fun j=>q∈S j).card≤N)
    (hRange:∀j∈I,∀q,χ j q∈Icc (0:ℝ) 1)
    (hDer:∀j∈I,∀q,‖fderiv ℝ (χ j) q‖≤D/r):
    let Z j q:=χ j q•Y q
    let A:=∫ q,‖radialTangentField Y q‖^2∂sphereVolume n
    let B:=∫ q,‖oneFormJetRep Y q‖^2∂sphereVolume n
    (∑ j∈I,∫ q,‖radialTangentField (Z j) q‖^2∂sphereVolume n)≤(N:ℝ)*A ∧
    (∑ j∈I,∫ q,‖oneFormJetRep (Z j) q‖^2∂sphereVolume n)≤(N:ℝ)*(2*(max 1 (2*D))^2*B+2*((max 1 (2*D))/r)^2*A) := by
  intro Z A B
  let C:=max 1 (2*D)
  have hC:0≤C:=zero_le_one.trans (le_max_left _ _)
  let μ:=sphereVolume n
  have hSphere:∀ᵐ q∂μ,q∈unitSphere n:=ae_restrict_mem (μ:=(μHE[n+1]:Measure V)) (isCompact_unitSphere n).measurableSet
  have hZ j:ContDiff ℝ ∞ (Z j):=(hχ j).smul hY
  have hOff j (hj:j∈I) {q:V} (hq:q∈unitSphere n) (ho:q∉S j):oneFormJetRep (Z j) q=0:=by
    apply projectorVariable_jet_zero_off_support hq
    intro h
    apply ho
    apply hSupp j hj
    apply closure_mono _ h
    intro x hx
    by_contra hχ0
    exact mem_support.mp hx (by simp [Z,notMem_support.mp hχ0])
  have hValue j (hj:j∈I) {q:V} (hq:q∈unitSphere n):
      ‖radialTangentField (Z j) q‖^2≤(S j).indicator (fun q=>‖radialTangentField Y q‖^2) q:=by
    by_cases hqS:q∈S j
    · rw [indicator_of_mem hqS]
      change ‖radialTangentField (fun q=>χ j q•Y q) q‖^2≤_
      rw [radialTangentField_smul]
      change ‖χ j (radialRetraction q)•radialTangentField Y q‖^2≤_
      rw [radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,
        Real.norm_of_nonneg (hRange j hj q).1]
      exact pow_le_pow_left₀ (mul_nonneg (hRange j hj q).1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hRange j hj q).2) 2
    · rw [indicator_of_notMem hqS]
      have hn:χ j q=0:=image_eq_zero_of_notMem_tsupport fun h=>hqS (hSupp j hj h)
      simp [Z,radialTangentField_smul,radialExtension,radialRetraction_eq_self_of_norm_eq_one hq,hn]
  have hJet j (hj:j∈I) {q:V} (hq:q∈unitSphere n):
      ‖oneFormJetRep (Z j) q‖^2≤(S j).indicator
        (fun q=>2*C^2*‖oneFormJetRep Y q‖^2+2*(C/r)^2*‖radialTangentField Y q‖^2) q:=by
    by_cases hqS:q∈S j
    · rw [indicator_of_mem hqS]
      apply projectorVariable_product_jet_pointwise (hχ j) hY hq hr hC
      · exact (abs_of_nonneg (hRange j hj q).1).trans_le ((hRange j hj q).2.trans (le_max_left _ _))
      · exact (projectorVariable_roundGradient_norm (ψ:=χ j) hq).trans
          ((mul_le_mul_of_nonneg_left (hDer j hj q) (by norm_num)).trans (by
            rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (le_max_right _ _) hr.le))
    · rw [indicator_of_notMem hqS,hOff j hj hq hqS,norm_zero];simp
  have hA:Integrable (fun q=>‖radialTangentField Y q‖^2) μ:=(projectorVariable_radialValue_memLp hY).integrable_norm_pow (by decide)
  have hB:Integrable (fun q=>‖oneFormJetRep Y q‖^2) μ:=(memLp_oneFormJetRep hY).integrable_norm_pow (by decide)
  let F q:=2*C^2*‖oneFormJetRep Y q‖^2+2*(C/r)^2*‖radialTangentField Y q‖^2
  have hF:Integrable F μ:=(hB.const_mul _).add (hA.const_mul _)
  have hN' :∀ᵐ q∂μ,∑ j∈I,(S j).indicator (fun _=>(1:ℝ)) q≤(N:ℝ):=by
    filter_upwards [hSphere] with q hq
    simp only [indicator_apply,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hN q hq
  constructor
  · calc
      _≤∑ j∈I,∫q in S j,‖radialTangentField Y q‖^2∂μ:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [←integral_indicator (hS j hj)]
        apply integral_mono_ae ((projectorVariable_radialValue_memLp (hZ j)).integrable_norm_pow (by decide)) (hA.indicator (hS j hj))
        exact hSphere.mono (fun _ hq=>hValue j hj hq)
      _≤_:=sum_setIntegral_le_of_ae_overlap I μ S _ _ hS hA (Eventually.of_forall fun _=>sq_nonneg _) hN'
  · calc
      _≤∑ j∈I,∫q in S j,F q∂μ:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [←integral_indicator (hS j hj)]
        apply integral_mono_ae ((memLp_oneFormJetRep (hZ j)).integrable_norm_pow (by decide)) (hF.indicator (hS j hj))
        exact hSphere.mono (fun _ hq=>hJet j hj hq)
      _≤(N:ℝ)*∫ q,F q∂μ:=sum_setIntegral_le_of_ae_overlap I μ S F _ hS hF (Eventually.of_forall fun _=>by dsimp [F];positivity) hN'
      _=_:=by dsimp [F,A,B,C];rw [integral_add (hB.const_mul _) (hA.const_mul _),integral_const_mul,integral_const_mul]

end YauGap.Rotation
