module

public import YauGap.Rotation.ProjectorVariableActualDual
public import YauGap.Spectral.NormalChainIntrinsicTests
public import YauGap.Limit.ActualMajorantEnergy

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Frequency YauGap.Normal YauGap.Resolvent YauGap.Intrinsic YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The zero-mean actual filter annihilates the constant mode of an arbitrary
test; the centered B-form Cauchy inequality gives the true residual bound. -/
theorem projectorVariable_cross_residual {M:Set V} (hM:Hypersurface M) (hn:0<n)
    {κ:ℝ} (hκ:0<κ) (u v:SmoothPhysicalTrace n) (hv:v.vec hM∈centered hM) :
    |κ*thresholdForm M u.value v.value|≤
      Real.sqrt (κ*dirichletEnergy M u.value)*
        Real.sqrt (centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M)
          ((n:ℝ)/2) v.value) := by
  have hr:=actual_centeredPhysicalTest_repr hM u
  dsimp only at hr
  have hvR:=centeredPhysicalTest_repr_of_centered hM v hv
  have hB:=B_eq hM hr hvR
  rw [thresholdForm_sub_const_left_of_mean_zero hM u.smooth.continuous v.smooth.continuous
    (repr_mean hM hvR)] at hB
  have hU : B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u)≤dirichletEnergy M u.value:=by
    rw [B_eq hM hr hr,thresholdForm,dirichletForm_self,surfaceInner_self]
    have hc:0≤surfaceMass M (fun q=>u.value q-∫ x,u.value x∂areaProbability M):=
      integral_nonneg fun _=>sq_nonneg _
    refine (sub_le_self _ (mul_nonneg (by positivity) hc)).trans_eq ?_
    unfold dirichletEnergy
    simp only [surfaceGradient_sub_const]
  rw [←hB,abs_mul,abs_of_pos hκ,←centeredPhysicalTest_scaled_defect hM hκ,
    Real.sqrt_mul hκ.le,Real.sqrt_mul hκ.le]
  have h:=normal_chain_B_cauchy hM hn (centeredPhysicalTest hM u) (centeredPhysicalTest hM v)
  calc
    _≤κ*(Real.sqrt (B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u))*
        Real.sqrt (B hM (centeredPhysicalTest hM v) (centeredPhysicalTest hM v))):=
      mul_le_mul_of_nonneg_left h hκ.le
    _≤κ*(Real.sqrt (dirichletEnergy M u.value)*
        Real.sqrt (B hM (centeredPhysicalTest hM v) (centeredPhysicalTest hM v))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _)) hκ.le
    _=_:=by
      calc
        _=(Real.sqrt κ)^2*(Real.sqrt (dirichletEnergy M u.value)*Real.sqrt (B hM (centeredPhysicalTest hM v) (centeredPhysicalTest hM v))):=by rw [Real.sq_sqrt hκ.le]
        _=_:=by ring

/-- True intrinsic product test on the selected physical filter, with
arbitrary changing supported cutoff and its actual scaled energy bound. -/
theorem selected_projectorVariable_cutoff_residual {M:ℕ→Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) (ψ:ℕ→V→ℝ) (hψ:∀i,ContDiff ℝ ∞ (ψ i))
    {K:ℝ} (hK:0≤K)
    (hTest:∀i,P.κ i*dirichletEnergy (M (P.k i))
      (fun y=>ψ i y*(P.filtered hn).f i y)≤K) :
    Tendsto (fun i=>P.κ i*thresholdForm (M (P.k i))
      (fun y=>ψ i y*(P.filtered hn).f i y) ((P.filtered hn).f i)) atTop (𝓝 0) := by
  let t i:=P.σ i/P.κ i
  have ht i:0<t i:=div_pos (P.hσ i) (P.hκ i)
  let F i:=filterF (hM (P.k i)) hn (ht i) (P.u i)
  let U i:SmoothPhysicalTrace n:=⟨fun y=>ψ i y*(F i).value y,(hψ i).mul (F i).smooth⟩
  have hF (i:ℕ):(F i).vec (hM (P.k i))∈centered (hM (P.k i)):=
    physicalFilter_centered (hM (P.k i)) hn (ht i) (n+8) (n+8) (by omega) (P.u i)
  let Q:=P.filtered hn
  let D i:=centeredIntrinsicDefect (M (P.k i)) (Q.area i) ((n:ℝ)/2) (F i).value
  have hD:Tendsto D atTop (𝓝 0):=physicalFilter_scaled_defect_tendsto hn
    (fun i=>M (P.k i)) (fun i=>hM (P.k i)) t P.κ ht P.hκ P.u
    (n+8) (n+8) (n+8) P.defect_zero
  have htD:Tendsto (fun i=>Real.sqrt K*Real.sqrt (D i)) atTop (𝓝 0):=
    by simpa only [Real.sqrt_zero,mul_zero] using hD.sqrt.const_mul (Real.sqrt K)
  apply squeeze_zero_norm _ htD
  intro i
  rw [Real.norm_eq_abs]
  exact (projectorVariable_cross_residual (hM (P.k i)) hn (P.hκ i) (U i) (F i) (hF i)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hTest i)) (Real.sqrt_nonneg _))

/-- Actual intrinsic energy identity at the selected filter, in scaled
physical measure, including its cutoff cross term. -/
theorem selected_projectorVariable_cutoff_identity {M:ℕ→Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) (i:ℕ) {ψ:V→ℝ} (hψ:ContDiff ℝ ∞ ψ) :
    let Q:=P.filtered hn
    (∫ y,ψ y*‖surfaceGradient (Q.M i) (Q.f i) y‖^2∂Q.area i)=
      (n:ℝ)/2*(∫ y,ψ y*(Q.f i y)^2∂Q.area i)-
      (∫ y,Q.f i y*⟪surfaceGradient (Q.M i) (Q.f i) y,surfaceGradient (Q.M i) ψ y⟫_ℝ∂Q.area i)+
      P.κ i*thresholdForm (Q.M i) (fun y=>ψ y*Q.f i y) (Q.f i) := by
  let Q:=P.filtered hn
  have h:=normal_chain_intrinsic_product_identity (Q.hM i) (Q.f i) ψ (Q.hf i) hψ
  have hA:Integrable (fun y=>ψ y*‖surfaceGradient (Q.M i) (Q.f i) y‖^2) (surfaceMeasure (Q.M i)):=
    surface_integrable_of_continuousOn (Q.hM i) (hψ.continuous.continuousOn.mul
      ((continuousOn_surfaceGradient (Q.hM i).2.2.2.1 ((Q.hf i).of_le (by simp))).norm.pow 2))
  have hB:Integrable (fun y=>Q.f i y*⟪surfaceGradient (Q.M i) (Q.f i) y,
      surfaceGradient (Q.M i) ψ y⟫_ℝ) (surfaceMeasure (Q.M i)):=
    surface_integrable_of_continuousOn (Q.hM i) ((Q.hf i).continuous.continuousOn.mul
      ((continuousOn_surfaceGradient (Q.hM i).2.2.2.1 ((Q.hf i).of_le (by simp))).inner
        (continuousOn_surfaceGradient (Q.hM i).2.2.2.1 (hψ.of_le (by simp)))))
  rw [integral_add hA hB] at h
  dsimp only
  change _=_
  simp only [Q,PhysicalNormalSequence.area,integral_smul_measure,ENNReal.toReal_ofReal (P.hκ i).le,smul_eq_mul]
  rw [show (P.filtered hn).κ i = P.κ i from rfl,ENNReal.toReal_ofReal (P.hκ i).le]
  nlinarith only [congrArg (fun x:ℝ=>P.κ i*x) h]

end YauGap.Rotation
