module
public import YauGap.Hodge.ActualProductTestPoisson
public import YauGap.Hodge.ActualProductTestSelectedHodge

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The true selected intrinsic residual vanishes on a moving compact
potential product with the original scaled trace gradient budget. -/
theorem actualProduct_selected_residual {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (v:ℕ→V→ℝ)(d:ℕ→V→V)(A:∀i,ActualProductTraceData (M (P.k i)) (v i) (d i))
    {C:ℝ}(hC:0≤C)
    (hEnergy:∀i,P.κ i*(∫x,‖d i x‖^2∂surfaceMeasure (M (P.k i)))≤C):
    let Q:=P.filtered hn
    Tendsto (fun i=>(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,d i x⟫_ℝ∂Q.area i)-
      (n:ℝ)/2*(∫x,Q.f i x*v i x∂Q.area i)) atTop (𝓝 0):=by
  dsimp only
  let Q:=P.filtered hn
  let t i:=P.σ i/P.κ i
  have ht i:0<t i:=div_pos (P.hσ i) (P.hκ i)
  let F i:=filterF (hM (P.k i)) hn (ht i) (P.u i)
  have hF(i:ℕ):(F i).vec (hM (P.k i))∈centered (hM (P.k i)):=
    physicalFilter_centered (hM (P.k i)) hn (ht i) (n+8) (n+8) (by omega) (P.u i)
  let D i:=centeredIntrinsicDefect (M (P.k i)) (Q.area i) ((n:ℝ)/2) (F i).value
  have hD:Tendsto D atTop (𝓝 0):=physicalFilter_scaled_defect_tendsto hn
    (fun i=>M (P.k i)) (fun i=>hM (P.k i)) t P.κ ht P.hκ P.u
    (n+8) (n+8) (n+8) P.defect_zero
  have hRight:Tendsto (fun i=>Real.sqrt C*Real.sqrt (D i)) atTop (𝓝 0):=
    by simpa only[Real.sqrt_zero,mul_zero] using hD.sqrt.const_mul (Real.sqrt C)
  apply squeeze_zero_norm _ hRight
  intro i
  rw[Real.norm_eq_abs]
  have h:=actualProduct_trace_residual (hM (P.k i)) hn (A i) (F i) (hF i) (P.hκ i)
  refine ?_ 
  have hEq:(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,d i x⟫_ℝ∂Q.area i)-
      (n:ℝ)/2*(∫x,Q.f i x*v i x∂Q.area i)=
      P.κ i*((∫x,⟪d i x,surfaceGradient (M (P.k i)) (F i).value x⟫_ℝ∂surfaceMeasure (M (P.k i)))-
      (n:ℝ)/2*(∫x,v i x*(F i).value x∂surfaceMeasure (M (P.k i)))):=by
    change _=_
    have h1: (∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,d i x⟫_ℝ∂Q.area i)=
      P.κ i*(∫x,⟪d i x,surfaceGradient (M (P.k i)) (F i).value x⟫_ℝ∂surfaceMeasure (M (P.k i))) :=by
      simp only[Q,PhysicalNormalSequence.area,integral_smul_measure,smul_eq_mul]
      rw[show (P.filtered hn).κ i=P.κ i from rfl,ENNReal.toReal_ofReal (P.hκ i).le]
      change P.κ i*(∫x,⟪surfaceGradient (M (P.k i)) (F i).value x,d i x⟫_ℝ∂surfaceMeasure (M (P.k i)))=_
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x=>real_inner_comm _ _
    have h2:(∫x,Q.f i x*v i x∂Q.area i)=
      P.κ i*(∫x,v i x*(F i).value x∂surfaceMeasure (M (P.k i))):=by
      simp only[Q,PhysicalNormalSequence.area,integral_smul_measure,smul_eq_mul]
      rw[show (P.filtered hn).κ i=P.κ i from rfl,ENNReal.toReal_ofReal (P.hκ i).le]
      change P.κ i*(∫x,(F i).value x*v i x∂surfaceMeasure (M (P.k i)))=_
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun _=>mul_comm _ _
    rw[h1,h2]
    ring
  change |(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,d i x⟫_ℝ∂Q.area i)-
      (n:ℝ)/2*(∫x,Q.f i x*v i x∂Q.area i)|≤_
  rw[hEq]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hEnergy i)) (Real.sqrt_nonneg _))

end YauGap.Hodge
