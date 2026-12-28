module

public import YauGap.Rotation.ProjectorVariableActualC1Dual

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_C1_jet_add {Y Z:V→V} (hY:ContDiff ℝ 1 Y) (hZ:ContDiff ℝ 1 Z)
    {q:V} (hq:‖q‖=1) :
    oneFormJetRep (fun x=>Y x+Z x) q=oneFormJetRep Y q+oneFormJetRep Z q := by
  have hy:=hY.differentiable_one q
  have hz:=hZ.differentiable_one q
  have hD:covariantDerivative (fun x=>Y x+Z x) q=covariantDerivative Y q+covariantDerivative Z q:=by
    apply ContinuousLinearMap.ext
    intro v
    rw [projectorVariable_C1_covariant_formula hq (show DifferentiableAt ℝ (fun x=>Y x+Z x) q from hy.add hz)]
    change _=covariantDerivative Y q v+covariantDerivative Z q v
    rw [projectorVariable_C1_covariant_formula hq hy,projectorVariable_C1_covariant_formula hq hz,
      show fderiv ℝ (fun x=>Y x+Z x) q=fderiv ℝ Y q+fderiv ℝ Z q from (hy.hasFDerivAt.add hz.hasFDerivAt).fderiv]
    change sphereTangentProjection q (fderiv ℝ Y q (sphereTangentProjection q v)+fderiv ℝ Z q (sphereTangentProjection q v))-
      ⟪Y q+Z q,q⟫_ℝ•sphereTangentProjection q v=_
    rw [map_add,inner_add_left,add_smul]
    abel
  rw [oneFormJetRep,oneFormJetRep,oneFormJetRep,radialTangentField_add,hD,
    ←covariantCoordinatesCLM_apply,map_add,covariantCoordinatesCLM_apply,covariantCoordinatesCLM_apply]
  rfl
theorem projectorVariable_C1_jet_smul {Y:V→V} (hY:ContDiff ℝ 1 Y) (a:ℝ) {q:V} (hq:‖q‖=1) :
    oneFormJetRep (fun x=>a • Y x) q=a • oneFormJetRep Y q := by
  have hy:=hY.differentiable_one q
  have hD:covariantDerivative (fun x=>a•Y x) q=a•covariantDerivative Y q:=by
    apply ContinuousLinearMap.ext
    intro v
    rw [projectorVariable_C1_covariant_formula hq (show DifferentiableAt ℝ (fun x=>a•Y x) q from ((contDiff_const (c:=a)).smul hY).differentiable_one q)]
    change _=a•covariantDerivative Y q v
    rw [projectorVariable_C1_covariant_formula hq hy]
    have he:fderiv ℝ (fun x=>a•Y x) q=a•fderiv ℝ Y q:=hy.hasFDerivAt.const_smul a |>.fderiv
    rw [he]
    change sphereTangentProjection q (a•fderiv ℝ Y q (sphereTangentProjection q v))-
      ⟪a•Y q,q⟫_ℝ•sphereTangentProjection q v=_
    rw [map_smul,real_inner_smul_left,←smul_smul,←smul_sub]
  rw [oneFormJetRep,oneFormJetRep,poissonTensor_radial_const_smul,hD,←covariantCoordinatesCLM_apply,map_smul,covariantCoordinatesCLM_apply]
  rfl

theorem projectorVariable_C1_jet_norm_sq (Y:V→V) (hY:ContDiff ℝ 1 Y) :
    ‖projectorVariable_C1JetL2 Y hY‖^2=∫ q,‖oneFormJetRep Y q‖^2∂sphereVolume n := by
  simp_rw [oneFormJetRep_norm_sq]
  exact projectorVariable_C1JetL2_norm Y hY
theorem projectorVariable_C1_jet_sum {ι:Type*} (I:Finset ι) (Y:ι→V→V)
    (hY:∀ i,ContDiff ℝ 1 (Y i)) (a:ι→ℝ) {q:V} (hq:‖q‖=1) :
    oneFormJetRep (fun x=>∑ i∈I,a i•Y i x) q=∑ i∈I,a i•oneFormJetRep (Y i) q := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,projectorVariable_jet_zero]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    have hc (j:ι):ContDiff ℝ 1 (fun x=>a j•Y j x):=(contDiff_const (c:=a j)).smul (hY j)
    have hd : ContDiff ℝ 1 (fun x=>∑ j∈I,a j•Y j x):=ContDiff.sum fun j _=>hc j
    rw [projectorVariable_C1_jet_add (hc i) hd hq,projectorVariable_C1_jet_smul (hY i) (a i) hq,ih]

theorem projectorVariable_C1_jet_overlap {ι:Type*} (I:Finset ι) (Y:ι→V→V)
    (hY:∀ i,ContDiff ℝ 1 (Y i)) (S:ι→Set V) (N:ℕ)
    (hS:∀i∈I,tsupport (Y i)⊆S i)
    (hN:∀q∈unitSphere n,(I.filter fun i=>q∈S i).card≤N)
    {K:ℝ} (hK:0≤K) (hBound:∀i∈I,‖projectorVariable_C1JetL2 (Y i) (hY i)‖^2≤K)
    (a:ι→ℝ) (ha:∑ i∈I,a i^2≤1) :
    ‖projectorVariable_C1JetL2 (fun q=>∑ i∈I,a i•Y i q)
        (ContDiff.sum fun i _=>(show ContDiff ℝ 1 (fun q=>a i•Y i q) from (contDiff_const (c:=a i)).smul (hY i)))‖^2≤(N:ℝ)*K := by
  classical
  let Z:V→V:=fun q=>∑ i∈I,a i•Y i q
  have hZ:ContDiff ℝ 1 Z:=ContDiff.sum fun i _=>(show ContDiff ℝ 1 (fun q=>a i•Y i q) from (contDiff_const (c:=a i)).smul (hY i))
  let μ:=sphereVolume n
  have hSph : ∀ᵐ q∂μ,q∈unitSphere n:=ae_restrict_mem (μ:=(μHE[n+1]:Measure V))
    (isCompact_unitSphere n).measurableSet
  have hInt (i:ι) : Integrable (fun q=>‖oneFormJetRep (Y i) q‖^2) μ :=
    (projectorVariable_C1_jet_memLp (hY i)).integrable_norm_pow (by decide)
  have hpt:∀ᵐ q∂μ,‖oneFormJetRep Z q‖^2≤(N:ℝ)*∑ i∈I,a i^2*‖oneFormJetRep (Y i) q‖^2 := by
    filter_upwards [hSph] with q hq
    have hq1 : ‖q‖=1:=hq
    rw [show oneFormJetRep Z q=∑ i∈I,a i•oneFormJetRep (Y i) q from
      projectorVariable_C1_jet_sum I Y hY a hq1]
    exact projector_overlap_pointwise I (fun i=>{u : Unit|q∈S i})
      (fun i (_:Unit)=>oneFormJetRep (Y i) q) a N
      (fun i hi _ hz=>projectorVariable_jet_zero_off_support hq1 (fun hh=>hz (hS i hi hh)))
      () (hN q hq)
  change ‖projectorVariable_C1JetL2 Z hZ‖^2≤_
  rw [projectorVariable_C1_jet_norm_sq]
  calc
    _≤∫ q,(N:ℝ)*∑ i∈I,a i^2*‖oneFormJetRep (Y i) q‖^2∂μ :=
      integral_mono_ae ((projectorVariable_C1_jet_memLp hZ).integrable_norm_pow (by decide))
        ((integrable_finsetSum I fun i _=>(hInt i).const_mul _).const_mul _) hpt
    _=(N:ℝ)*∑ i∈I,a i^2*‖projectorVariable_C1JetL2 (Y i) (hY i)‖^2 := by
      rw [integral_const_mul,integral_finsetSum I (fun i _=>(hInt i).const_mul _)]
      apply congrArg ((N:ℝ)*·)
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul,←projectorVariable_C1_jet_norm_sq (Y i) (hY i)]
    _≤(N:ℝ)*K:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _≤∑ i∈I,a i^2*K:=Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hBound i hi) (sq_nonneg _)
        _≤_:=by rw [←Finset.sum_mul];simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hK


theorem projectorVariable_C1_finite_duality {M:Set V} (hM:Hypersurface M) {κ d:ℝ}
    (hd:0≤d) {f:V→ℝ} (hf:ContDiff ℝ ∞ f)
    (hDual:∀Y:V→V,∀hY:ContDiff ℝ 1 Y,
      |∫ q,⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ ∂(ENNReal.ofReal κ•surfaceMeasure M)|≤
        d*‖projectorVariable_C1JetL2 Y hY‖)
    {ι:Type*} (I:Finset ι) (Y:ι→V→V) (hY:∀i,ContDiff ℝ 1 (Y i))
    (S:ι→Set V) (N:ℕ) (hS:∀i∈I,tsupport (Y i)⊆S i)
    (hN:∀q∈unitSphere n,(I.filter fun i=>q∈S i).card≤N)
    {K:ℝ} (hK:0≤K) (hBound:∀i∈I,‖projectorVariable_C1JetL2 (Y i) (hY i)‖^2≤K) :
    ∑ i∈I,(∫ q,⟪surfaceGradient M f q,radialTangentField (Y i) q⟫_ℝ
      ∂(ENNReal.ofReal κ•surfaceMeasure M))^2≤d^2*(N:ℝ)*K := by
  let μ:=ENNReal.ofReal κ•surfaceMeasure M
  let L (i:ι):ℝ:=∫ q,⟪surfaceGradient M f q,radialTangentField (Y i) q⟫_ℝ∂μ
  let H:=∑ i∈I,(L i)^2
  have hH:0≤H:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  rcases hH.eq_or_lt with hzero|hpos
  · change H≤_
    rw [←hzero]
    positivity
  · let a i:=(Real.sqrt H)⁻¹*L i
    have ha:∑ i∈I,(a i)^2=1:=by
      simp only [a,mul_pow,←Finset.mul_sum]
      change (Real.sqrt H)⁻¹^2*H=1
      rw [inv_pow,Real.sq_sqrt hH,inv_mul_cancel₀ hpos.ne']
    let Z (q:V):V:=∑ i∈I,a i•Y i q
    have hZ:ContDiff ℝ 1 Z:=ContDiff.sum fun i _=>
      (show ContDiff ℝ 1 (fun q=>a i•Y i q) from (contDiff_const (c:=a i)).smul (hY i))
    have hJ:=projectorVariable_C1_jet_overlap I Y hY S N hS hN hK hBound a ha.le
    change ‖projectorVariable_C1JetL2 Z hZ‖^2≤_ at hJ
    have hI (i:ι):Integrable (fun q=>⟪surfaceGradient M f q,radialTangentField (Y i) q⟫_ℝ) μ:=by
      have hC:ContinuousOn (radialTangentField (Y i)) M:=by
        intro q hq
        have hq1:=hM.2.2.1 q hq
        have hq0:q≠0:=by intro h; simp [h] at hq1
        exact (contDiffAt_radialTangentField hq0 (hY i).contDiffAt).continuousAt.continuousWithinAt
      exact (surface_integrable_of_continuousOn hM
        ((continuousOn_surfaceGradient hM.2.2.2.1 (hf.of_le (by simp))).inner hC)).smul_measure
        ENNReal.ofReal_ne_top
    have hEq : (∫ q,⟪surfaceGradient M f q,radialTangentField Z q⟫_ℝ∂μ)=
        ∑ i∈I,a i*L i:=by
      have he (q:V):radialTangentField Z q=∑ i∈I,a i•radialTangentField (Y i) q:=by
        unfold Z
        rw [radialTangentField_finset_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [poissonTensor_radial_const_smul]
      simp_rw [he,inner_sum,real_inner_smul_right]
      rw [integral_finsetSum I (fun i _=>(hI i).const_mul _)]
      simp_rw [integral_const_mul,L]
    have hPair : ∑ i∈I,a i*L i=Real.sqrt H:=by
      simp only [a,mul_assoc,←pow_two,←Finset.mul_sum]
      change (Real.sqrt H)⁻¹*H=Real.sqrt H
      calc
        _ = (Real.sqrt H)⁻¹*(Real.sqrt H)^2 := congrArg _ (Real.sq_sqrt hH).symm
        _ = _ := by rw [pow_two,←mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne',one_mul]
    have hD:=hDual Z hZ
    change |∫ q,⟪surfaceGradient M f q,radialTangentField Z q⟫_ℝ∂μ|≤_ at hD
    rw [hEq,hPair,abs_of_nonneg (Real.sqrt_nonneg _)] at hD
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 2
    rw [Real.sq_sqrt hH,mul_pow] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left hJ (sq_nonneg d)).trans_eq (by ring))

/-- The literal uninserted dual-small estimate on the chosen physical
sequence for all finite supported smooth test families of bounded norm.
This estimate is uniform in the number of radii and tests. -/
theorem selected_projectorVariable_C1_finite_dual (P:SelectedPhysicalData (n:=n) M hM) (hn:0<n)
    {ι:Type*} (I:ℕ→Finset ι) (Y:ℕ→ι→V→V)
    (hY:∀i j,ContDiff ℝ 1 (Y i j)) (S:ℕ→ι→Set V) (N:ℕ)
    (hS:∀i j,j∈I i→tsupport (Y i j)⊆S i j)
    (hN:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    {K:ℝ} (hK:0≤K) (hBound:∀i j,j∈I i→‖projectorVariable_C1JetL2 (Y i j) (hY i j)‖^2≤K) :
    let Q:=P.filtered hn
    Tendsto (fun i=>(∑ j∈I i,(∫ q,⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i j) q⟫_ℝ ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) := by
  obtain ⟨e,he0,he,hDual⟩:=selected_projectorVariable_C1_dual_small P hn
  let Q:=P.filtered hn
  dsimp only
  apply squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (P.hσ i).le)
    (g:=fun i=>(e i)^2*(N:ℝ)*K) ?_
    (by simpa only [zero_pow (by decide:2≠0),zero_mul] using ((he.pow 2).mul_const (N:ℝ)).mul_const K)
  intro i
  have hh:=projectorVariable_C1_finite_duality (Q.hM i) (κ:=P.κ i)
    (d:=Real.sqrt (P.σ i)*e i) (mul_nonneg (Real.sqrt_nonneg _) (he0 i)) (Q.hf i)
    (hDual i) (I i) (Y i) (hY i) (S i) N (hS i) (hN i) hK (hBound i)
  rw [mul_pow,Real.sq_sqrt (P.hσ i).le] at hh
  apply (div_le_iff₀ (P.hσ i)).2
  exact hh.trans_eq (by ring)


end YauGap.Rotation
