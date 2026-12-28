module
public import YauGap.Limit.ActualPoissonSmoothChargeNormalize
public import YauGap.Limit.RootPoissonTorsionReference

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}

/-- Arbitrary smooth actual surface charges: the constant volume source,
all smooth chamber solutions on the same wall, strong intrinsic first-order
charge convergence, and strong regular Hessian/gradient convergence. -/
theorem exists_actual_smooth_charge_approx
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:LocalAmbient n→ℝ}(hb:ContDiff ℝ ∞ b) :
    let d:=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ
    ∃ (F:ℕ→ActualSmoothPoissonCharge M c d)
      (p:Lp (LocalAmbient n) 2 (sphereVolume n))
      (T:Lp (CovariantTensor n) 2 (sphereVolume n)),
      Tendsto (fun j=>(F j).bL2 hM) atTop (𝓝 (surfaceL2 hM b hb.continuous)) ∧
      Tendsto (fun j=>(F j).J hM) atTop (𝓝 (surfaceGradientL2 hM b (hb.of_le (by simp)))) ∧
      Tendsto (fun j=>(F j).p hM hc) atTop (𝓝 p) ∧
      Tendsto (fun j=>(F j).T hM hc) atTop (𝓝 T) := by
  obtain ⟨R,hR⟩:=rootPoisson_reference hM hc
  obtain ⟨F,hb',hJ,hP,hT⟩:=ActualSmoothPoissonCharge.exists_approx_of_reference hM hc hn R hR hb
  obtain ⟨p,hp⟩:=cauchySeq_tendsto_of_complete hP
  obtain ⟨T,hT'⟩:=cauchySeq_tendsto_of_complete hT
  exact ⟨F,p,T,hb',hJ,hp,hT'⟩

end YauGap.Limit
