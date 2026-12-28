module

public import YauGap.Hodge.PoissonFullTensorDivergence
public import YauGap.Hodge.GlobalTangentialApproxAtlas
public import YauGap.Rotation.ExponentialTensorReceiverPair
public import YauGap.Rotation.ProjectorOverlap

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_jet_zero (q:V) :
    oneFormJetRep (fun _ : V=>0) q=0 := by
  have hD : covariantDerivative (fun _ : V=>0) q=0 := by
    unfold covariantDerivative
    rw [radialTangentField_zero_fun,(hasFDerivAt_const (𝕜:=ℝ) (0:V) q).fderiv]
    simp
  rw [oneFormJetRep,radialTangentField_zero_fun,hD,←covariantCoordinatesCLM_apply,map_zero]
  rfl

theorem projectorVariable_jet_add {Y Z:V→V} (hY:ContDiff ℝ ∞ Y) (hZ:ContDiff ℝ ∞ Z)
    {q:V} (hq:‖q‖=1) :
    oneFormJetRep (fun x=>Y x+Z x) q=oneFormJetRep Y q+oneFormJetRep Z q := by
  have hq0:q≠0:=by intro h; simp [h] at hq
  rw [oneFormJetRep,oneFormJetRep,oneFormJetRep,radialTangentField_add,
    covariantDerivative_add_smooth hq0 hY hZ,←covariantCoordinatesCLM_apply,map_add,
    covariantCoordinatesCLM_apply,covariantCoordinatesCLM_apply]
  rfl

theorem projectorVariable_jet_smul {Y:V→V} (hY:ContDiff ℝ ∞ Y) (a:ℝ) {q:V} (hq:‖q‖=1) :
    oneFormJetRep (fun x=>a • Y x) q=a • oneFormJetRep Y q := by
  rw [oneFormJetRep,oneFormJetRep,poissonTensor_radial_const_smul,
    poissonTensor_covariant_const_smul q hq a hY,←covariantCoordinatesCLM_apply,map_smul,
    covariantCoordinatesCLM_apply]
  rfl

theorem projectorVariable_jet_sum {ι:Type*} (I:Finset ι) (Y:ι→V→V)
    (hY:∀ i,ContDiff ℝ ∞ (Y i)) (a:ι→ℝ) {q:V} (hq:‖q‖=1) :
    oneFormJetRep (fun x=>∑ i∈I,a i•Y i x) q=∑ i∈I,a i•oneFormJetRep (Y i) q := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,projectorVariable_jet_zero]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    have hc (j:ι):ContDiff ℝ ∞ (fun x=>a j•Y j x):=(contDiff_const (c:=a j)).smul (hY j)
    have hd : ContDiff ℝ ∞ (fun x=>∑ j∈I,a j•Y j x):=ContDiff.sum fun j _=>hc j
    rw [projectorVariable_jet_add (hc i) hd hq,projectorVariable_jet_smul (hY i) (a i) hq,ih]

theorem projectorVariable_jet_zero_off_support {Y:V→V} {q:V} (hq:‖q‖=1)
    (hOff:q∉tsupport Y) : oneFormJetRep Y q=0 := by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hNear : ∀ᶠ z in 𝓝 q,radialRetraction z∉tsupport Y := by
    have h:= (contDiffAt_radialRetraction (k:=1) hq0).continuousAt
    have hT:=h.tendsto
    rw [show radialRetraction q=q from radialRetraction_eq_self_of_norm_eq_one hq] at hT
    exact hT ((isClosed_tsupport Y).isOpen_compl.mem_nhds hOff)
  have he : radialTangentField Y=ᶠ[𝓝 q] fun _=>0:=by
    filter_upwards [hNear] with z hz
    have hzero : Y (radialRetraction z)=0:=notMem_support.mp (fun h=>hz (subset_closure h))
    simp [radialTangentField,hzero,roundProjection]
  have hd : fderiv ℝ (radialTangentField Y) q=0:=he.fderiv_eq.trans
    (hasFDerivAt_const (𝕜:=ℝ) (0:V) q).fderiv
  rw [oneFormJetRep,he.self_of_nhds,covariantDerivative,hd,ContinuousLinearMap.comp_zero,
    ←covariantCoordinatesCLM_apply,map_zero]
  rfl

/-- The norm in the actual spherical one-form jet space is the physical
volume integral of the pointwise full jet norm squared. -/
theorem projectorVariable_jet_norm_sq (Y:V→V) (hY:ContDiff ℝ ∞ Y) :
    ‖oneFormJetL2 Y hY‖^2=∫ q,‖oneFormJetRep Y q‖^2∂sphereVolume n := by
  simp_rw [oneFormJetRep_norm_sq]
  exact oneFormJetL2_norm_sq hY

/-- Bounded overlap controls the genuine H¹ norm of all combinations
with unit ℓ² coefficients, using the actual radial covariant jets. -/
theorem projectorVariable_jet_overlap {ι:Type*} (I:Finset ι) (Y:ι→V→V)
    (hY:∀ i,ContDiff ℝ ∞ (Y i)) (S:ι→Set V) (N:ℕ)
    (hS:∀i∈I,tsupport (Y i)⊆S i)
    (hN:∀q∈unitSphere n,(I.filter fun i=>q∈S i).card≤N)
    {K:ℝ} (hK:0≤K) (hBound:∀i∈I,‖oneFormJetL2 (Y i) (hY i)‖^2≤K)
    (a:ι→ℝ) (ha:∑ i∈I,a i^2≤1) :
    ‖oneFormJetL2 (fun q=>∑ i∈I,a i•Y i q)
        (ContDiff.sum fun i _=>(show ContDiff ℝ ∞ (fun q=>a i•Y i q) from (contDiff_const (c:=a i)).smul (hY i)))‖^2≤(N:ℝ)*K := by
  classical
  let Z:V→V:=fun q=>∑ i∈I,a i•Y i q
  have hZ:ContDiff ℝ ∞ Z:=ContDiff.sum fun i _=>(show ContDiff ℝ ∞ (fun q=>a i•Y i q) from (contDiff_const (c:=a i)).smul (hY i))
  let μ:=sphereVolume n
  have hSph : ∀ᵐ q∂μ,q∈unitSphere n:=ae_restrict_mem (μ:=(μHE[n+1]:Measure V))
    (isCompact_unitSphere n).measurableSet
  have hInt (i:ι) : Integrable (fun q=>‖oneFormJetRep (Y i) q‖^2) μ :=
    (memLp_oneFormJetRep (hY i)).integrable_norm_pow (by decide)
  have hpt:∀ᵐ q∂μ,‖oneFormJetRep Z q‖^2≤(N:ℝ)*∑ i∈I,a i^2*‖oneFormJetRep (Y i) q‖^2 := by
    filter_upwards [hSph] with q hq
    have hq1 : ‖q‖=1:=hq
    rw [show oneFormJetRep Z q=∑ i∈I,a i•oneFormJetRep (Y i) q from
      projectorVariable_jet_sum I Y hY a hq1]
    exact projector_overlap_pointwise I (fun i=>{u : Unit|q∈S i})
      (fun i (_:Unit)=>oneFormJetRep (Y i) q) a N
      (fun i hi _ hz=>projectorVariable_jet_zero_off_support hq1 (fun hh=>hz (hS i hi hh)))
      () (hN q hq)
  change ‖oneFormJetL2 Z hZ‖^2≤_
  rw [projectorVariable_jet_norm_sq]
  calc
    _≤∫ q,(N:ℝ)*∑ i∈I,a i^2*‖oneFormJetRep (Y i) q‖^2∂μ :=
      integral_mono_ae ((memLp_oneFormJetRep hZ).integrable_norm_pow (by decide))
        ((integrable_finsetSum I fun i _=>(hInt i).const_mul _).const_mul _) hpt
    _=(N:ℝ)*∑ i∈I,a i^2*‖oneFormJetL2 (Y i) (hY i)‖^2 := by
      rw [integral_const_mul,integral_finsetSum I (fun i _=>(hInt i).const_mul _)]
      apply congrArg ((N:ℝ)*·)
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul,←projectorVariable_jet_norm_sq (Y i) (hY i)]
    _≤(N:ℝ)*K:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _≤∑ i∈I,a i^2*K:=Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hBound i hi) (sq_nonneg _)
        _≤_:=by rw [←Finset.sum_mul];simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hK

end YauGap.Rotation
