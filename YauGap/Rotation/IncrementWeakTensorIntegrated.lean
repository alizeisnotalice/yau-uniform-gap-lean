module
public import YauGap.Rotation.IncrementWeakTensorHS

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V

def incrementTensorH1Sq (H:V→B):ℝ:=
  ∑ i:Fin (n+2),∫q,‖oneFormJetRep (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖^2∂sphereVolume n

theorem incrementTensorH1Sq_nonneg (H:V→B):0 ≤ incrementTensorH1Sq H:=by
  unfold incrementTensorH1Sq
  exact Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _

theorem increment_tensor_divergence_integrated (n:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ H:LocalAmbient n→LocalAmbient n→L[ℝ]LocalAmbient n,
      ContDiff ℝ ∞ H→(∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0)→
      (∫q,‖poissonFullTensorDiv H q‖^2∂sphereVolume n)≤C*incrementTensorH1Sq H:=by
  obtain ⟨C,hC,hB⟩:=increment_tensor_divergence_HS_pointwise n
  refine ⟨C,hC,?_⟩
  intro H hH hTan
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let J(i:Fin (n+2))(q:LocalAmbient n):ℝ:=‖oneFormJetRep (fun y=>H y (b i)) q‖^2
  have hJ(i:Fin (n+2)):Integrable (J i) (sphereVolume n):=by
    have hM:=memLp_oneFormJetRep (hH.clm_apply (contDiff_const (c:=b i)))
    exact (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
  have hD:MemLp (poissonFullTensorDiv H) 2 (sphereVolume n):=
    sphere_memLp_of_continuousOn (fun q hq=>(poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt)
  have hR:Integrable (fun q=>C*(∑ i:Fin (n+2),J i q)) (sphereVolume n):=
    (integrable_finsetSum _ (fun i _=>hJ i)).const_mul C
  have hAE:∀ᵐ q∂sphereVolume n,‖q‖=1:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
    exact mem_sphere_zero_iff_norm.mp hq
  calc
    _≤∫q,C*(∑i,J i q)∂sphereVolume n:=by
      apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD) hR
      filter_upwards [hAE] with q hq
      refine (hB H q hq (hTan q hq)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      apply Finset.sum_le_sum
      intro i _
      unfold J
      rw [oneFormJetRep_norm_sq,radialTangentField_eq _ hq (hTan q hq (b i))]
      exact le_of_eq (add_comm _ _)
    _=_:=by
      rw [integral_const_mul,integral_finsetSum _ (fun i _=>hJ i)]
      rfl

end YauGap.Rotation
