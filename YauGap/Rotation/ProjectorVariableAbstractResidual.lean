module
public import YauGap.Rotation.ProjectorVariableActualResidual

public import YauGap.Rotation.ProjectorVariableActualDual
public import YauGap.Spectral.NormalChainIntrinsicTests
public import YauGap.Limit.ActualMajorantEnergy

public import YauGap.Rotation.ProjectorVariableAbstractData

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Frequency YauGap.Normal YauGap.Resolvent YauGap.Intrinsic YauGap.Spectral

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem abstract_projectorVariable_cutoff_residual (Q:ProjectorVariableAbstractData n) (hn:0<n) (hCent:Q.Centered) (ψ:ℕ→V→ℝ) (hψ:∀i,ContDiff ℝ ∞ (ψ i))
    {K:ℝ} (hK:0≤K)
    (hTest:∀i,Q.κ i*dirichletEnergy (Q.M i)
      (fun y=>ψ i y*Q.f i y)≤K) :
    Tendsto (fun i=>Q.κ i*thresholdForm (Q.M i)
      (fun y=>ψ i y*Q.f i y) (Q.f i)) atTop (𝓝 0) := by
  let F (i:ℕ):SmoothPhysicalTrace n:=⟨Q.f i,Q.hf i⟩
  let U i:SmoothPhysicalTrace n:=⟨fun y=>ψ i y*(F i).value y,(hψ i).mul (F i).smooth⟩
  have hF (i:ℕ):(F i).vec (Q.hM i)∈centered (Q.hM i):=Q.centered_vec hCent i
  let D i:=centeredIntrinsicDefect (Q.M i) (Q.area i) ((n:ℝ)/2) (F i).value
  have hD:Tendsto D atTop (𝓝 0):=hCent.2
  have htD:Tendsto (fun i=>Real.sqrt K*Real.sqrt (D i)) atTop (𝓝 0):=
    by simpa only [Real.sqrt_zero,mul_zero] using hD.sqrt.const_mul (Real.sqrt K)
  apply squeeze_zero_norm _ htD
  intro i
  rw [Real.norm_eq_abs]
  exact (projectorVariable_cross_residual (Q.hM i) hn (Q.hκ i) (U i) (F i) (hF i)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hTest i)) (Real.sqrt_nonneg _))

/-- Actual intrinsic energy identity at the selected filter, in scaled
physical measure, including its cutoff cross term. -/
theorem abstract_projectorVariable_cutoff_identity (Q:ProjectorVariableAbstractData n) (hn:0<n)  (i:ℕ) {ψ:V→ℝ} (hψ:ContDiff ℝ ∞ ψ) :

    (∫ y,ψ y*‖surfaceGradient (Q.M i) (Q.f i) y‖^2∂Q.area i)=
      (n:ℝ)/2*(∫ y,ψ y*(Q.f i y)^2∂Q.area i)-
      (∫ y,Q.f i y*⟪surfaceGradient (Q.M i) (Q.f i) y,surfaceGradient (Q.M i) ψ y⟫_ℝ∂Q.area i)+
      Q.κ i*thresholdForm (Q.M i) (fun y=>ψ y*Q.f i y) (Q.f i) := by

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
  change _=_
  simp only [ProjectorVariableAbstractData.area,integral_smul_measure,ENNReal.toReal_ofReal (Q.hκ i).le,smul_eq_mul]
  nlinarith only [congrArg (fun x:ℝ=>Q.κ i*x) h]


end YauGap.Rotation
