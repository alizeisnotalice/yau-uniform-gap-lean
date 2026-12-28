module
public import YauGap.Rotation.IncrementSelectedErrorNormalization
public import YauGap.Rotation.ProjectorVariableActualComponentList
public import YauGap.Rotation.IncrementErrorSupSequence

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
variable {M:ℕ → Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2 ≤ n}

set_option maxHeartbeats 3000000 in
/-- Both signed component test pairings use exactly the same physical
normalization, with the original positive f denominator on χ support. -/
theorem projectorChi_error_value_eq (T:ActualSelectedSamplingFrame P hn)
    (i:ℕ)(j:ℤ)(hj:j  ∈  T.F.I i)(Φ:ℝ → ℝ)(hΦ:ContDiff ℝ ∞ Φ)
    (b:SmoothSphereTests n)(v e:Fin (n+2)):
    let Q:=P.filtered (show 0<n by omega)
    let Err:=incrementSelectedErrPhysical T i j Φ
    incrementErrorValue (Q.M i) (Q.c i) (fun q:S=>incrementSelectedErr T i j Φ q) b v e =
      W⁻¹*(|(∫q,⟪Err q,incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector e)
          (fun _=>coordinateVector v) (gradient b.val) q⟫_ℝ∂Q.area i)|+
       |(∫q,incrementScalarDivTest b.val (coordinateVector v) q*
          ⟪Err q,coordinateVector e⟫_ℝ∂Q.area i)|) := by
  let Q:=P.filtered (show 0<n by omega)
  let Err:=incrementSelectedErrPhysical T i j Φ
  let φ:=incrementScalarDivTest b.val (coordinateVector v)
  let Z:=incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector e)
    (fun _=>coordinateVector v) (gradient b.val)
  let E(q:V):V:=φ q•coordinateVector e
  have hW:0<W:=roundVolume_mass_pos n
  have hN:=continuousOn_outwardSphereNormal (Q.hM i) (Q.hc i)
  have hMC:(Q.M i)  ⊆  sphere (0:V) 1:=fun q hq=>mem_sphere_zero_iff_norm.mpr ((Q.hM i).2.2.1 q hq)
  have hX:ContinuousOn (radialTangentField (fun _:V=>coordinateVector v)) (Q.M i):=
    (increment_radial_continuousOn contDiff_const).mono hMC
  have hY:ContinuousOn (radialTangentField (gradient b.val)) (Q.M i):=
    (increment_radial_continuousOn (smooth_gradient_contDiff b.property)).mono hMC
  have hZ:ContinuousOn Z (Q.M i):=by
    unfold Z incrementSurfaceWedgeTest
    exact ((continuousOn_const (c:=coordinateVector e)).inner (𝕜:=ℝ) hN).smul (((hY.inner (𝕜:=ℝ) hN).smul hX).sub ((hX.inner (𝕜:=ℝ) hN).smul hY))
  have hE:ContinuousOn E (Q.M i):=(increment_scalarDivTest_smooth b.property (coordinateVector v)).continuous.continuousOn.smul continuousOn_const
  have h1:=increment_selected_error_pair_physical T i j hj Φ hΦ Z hZ
  have h2:=increment_selected_error_pair_physical T i j hj Φ hΦ E hE
  change (∫q:S,⟪incrementSelectedErr T i j Φ q,Z q⟫_ℝ∂sphericalSurfaceMeasure (Q.M i))=
    W⁻¹*(∫q,⟪Err q,Z q⟫_ℝ∂Q.area i) at h1
  change (∫q:S,⟪incrementSelectedErr T i j Φ q,E q⟫_ℝ∂sphericalSurfaceMeasure (Q.M i))=
    W⁻¹*(∫q,⟪Err q,E q⟫_ℝ∂Q.area i) at h2
  simp only [E,real_inner_smul_right] at h2
  change |∫q:S,⟪incrementSelectedErr T i j Φ q,Z q⟫_ℝ∂sphericalSurfaceMeasure (Q.M i)|+
    |∫q:S,φ q*⟪incrementSelectedErr T i j Φ q,coordinateVector e⟫_ℝ∂sphericalSurfaceMeasure (Q.M i)| =
    W⁻¹*(|∫q,⟪Err q,Z q⟫_ℝ∂Q.area i|+|∫q,φ q*⟪Err q,coordinateVector e⟫_ℝ∂Q.area i|)
  rw [h1,h2,abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hW.le)]
  ring

end YauGap.Rotation
