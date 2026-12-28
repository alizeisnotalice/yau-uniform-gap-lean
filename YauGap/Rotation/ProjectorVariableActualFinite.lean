module

public import YauGap.Rotation.ProjectorVariableActualDual
public import YauGap.Rotation.ProjectorVariableActualJet

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- True linear combinations of the physical smooth tests, not arbitrary
independent value-and-derivative pairs. -/
theorem projectorVariable_finite_duality {M:Set V} (hM:Hypersurface M) {κ d:ℝ}
    (hd:0≤d) {f:V→ℝ} (hf:ContDiff ℝ ∞ f)
    (hDual:∀Y:V→V,∀hY:ContDiff ℝ ∞ Y,
      |∫ q,⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ ∂(ENNReal.ofReal κ•surfaceMeasure M)|≤
        d*‖oneFormJetL2 Y hY‖)
    {ι:Type*} (I:Finset ι) (Y:ι→V→V) (hY:∀i,ContDiff ℝ ∞ (Y i))
    (S:ι→Set V) (N:ℕ) (hS:∀i∈I,tsupport (Y i)⊆S i)
    (hN:∀q∈unitSphere n,(I.filter fun i=>q∈S i).card≤N)
    {K:ℝ} (hK:0≤K) (hBound:∀i∈I,‖oneFormJetL2 (Y i) (hY i)‖^2≤K) :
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
    have hZ:ContDiff ℝ ∞ Z:=ContDiff.sum fun i _=>
      (show ContDiff ℝ ∞ (fun q=>a i•Y i q) from (contDiff_const (c:=a i)).smul (hY i))
    have hJ:=projectorVariable_jet_overlap I Y hY S N hS hN hK hBound a ha.le
    change ‖oneFormJetL2 Z hZ‖^2≤_ at hJ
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
theorem selected_projectorVariable_finite_dual (P:SelectedPhysicalData (n:=n) M hM) (hn:0<n)
    {ι:Type*} (I:ℕ→Finset ι) (Y:ℕ→ι→V→V)
    (hY:∀i j,ContDiff ℝ ∞ (Y i j)) (S:ℕ→ι→Set V) (N:ℕ)
    (hS:∀i j,j∈I i→tsupport (Y i j)⊆S i j)
    (hN:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    {K:ℝ} (hK:0≤K) (hBound:∀i j,j∈I i→‖oneFormJetL2 (Y i j) (hY i j)‖^2≤K) :
    let Q:=P.filtered hn
    Tendsto (fun i=>(∑ j∈I i,(∫ q,⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i j) q⟫_ℝ ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) := by
  obtain ⟨e,he0,he,hDual⟩:=selected_projectorVariable_dual_small P hn
  let Q:=P.filtered hn
  dsimp only
  apply squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (P.hσ i).le)
    (g:=fun i=>(e i)^2*(N:ℝ)*K) ?_
    (by simpa only [zero_pow (by decide:2≠0),zero_mul] using ((he.pow 2).mul_const (N:ℝ)).mul_const K)
  intro i
  have hh:=projectorVariable_finite_duality (Q.hM i) (κ:=P.κ i)
    (d:=Real.sqrt (P.σ i)*e i) (mul_nonneg (Real.sqrt_nonneg _) (he0 i)) (Q.hf i)
    (hDual i) (I i) (Y i) (hY i) (S i) N (hS i) (hN i) hK (hBound i)
  rw [mul_pow,Real.sq_sqrt (P.hσ i).le] at hh
  apply (div_le_iff₀ (P.hσ i)).2
  exact hh.trans_eq (by ring)

end YauGap.Rotation
