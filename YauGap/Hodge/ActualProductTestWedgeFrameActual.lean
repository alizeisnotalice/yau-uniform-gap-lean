module
public import YauGap.Hodge.ActualProductTestWedgeFrameFinal
public import YauGap.Rotation.ProjectedGradientRegularSelectedFinal
public import YauGap.Limit.ActualSamplingFrameAngularActual

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:2≤n}

/-- Literal finite-profile Hodge alpha bounds on the actual selected
physical frame. The sharp angular bound supplies the actual regular
projected-gradient estimate at one fixed positive angular fraction,
so the entire alpha conclusion has no additional mathematical
hypothesis or independent family of selected data. -/
theorem actualProduct_frame_alpha (T:ActualSelectedSamplingFrame P hn)
    (μ:Measure (orthogonalStabilizer (0:V)))[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w):ActualSamplingFrameAlpha D:=by
  apply actualProduct_frame_alpha_of_regular T D
  obtain ⟨CA,bA,hCA,hbA,hA⟩:=actualSamplingFrame_angular T μ ν D
  obtain ⟨B,e,he0,he,hBound⟩:=hA bA hbA le_rfl
  have heSmall:∀ᶠ i in atTop,e i≤1:=(he.eventually (Iio_mem_nhds (by norm_num:0<(1:ℝ)))).mono (fun _ h=>h.le)
  let DA:=CA*bA+1
  have hDA:0≤DA:=by dsimp[DA];positivity
  have hSharp:∀ᶠ i in atTop,
      let Q:=P.filtered (show 0<n by omega)
      (∀j∈T.F.I i,0≤B i j∧∀s,0<s→s≤bA*T.F.r i j→(ENNReal.ofReal (Q.κ i)*roundVolume n univ)^2*
        ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure (Q.M i))
          (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
      ∑j∈T.F.I i,B i j≤DA*Q.σ i:=by
    filter_upwards[hBound,heSmall] with i hB hi
    intro Q
    have hσ:0<Q.σ i:=P.hσ i
    refine ⟨hB.1,?_⟩
    exact hB.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hi) hσ.le)
  unfold ActualProductSelectedRegularProjection
  intro ρ τ C₁ hρ hτ hC₁ FP A hA
  exact projectedRegular_selected_final (projectorVariable_frameContact T) hn T.a_pos T.Cpos T.Kpos T.δpos
    T.cap_pos T.εpos T.Bnonneg T.Lcpos a w D.hw D.haw μ ν hbA hDA B hSharp hρ hτ hC₁ FP A hA

end YauGap.Hodge
