module
public import YauGap.Rotation.ProjectorVariableActualComponentError

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- At a fixed finite profile list the true arbitrary chosen component
errors sum to o(σ) over both radii and profiles. The list is fixed while
i→∞, which is exactly the original order of limits. -/
theorem selected_projectorVariable_actual_component_error_list (T:ActualSelectedSamplingFrame P hn)
    {ι:Type*} (J:Finset ι) (Φ:ι→ℝ→ℝ)
    (hΦ:∀k∈J,ContDiff ℝ ∞ (Φ k)) (hc:∀k∈J,HasCompactSupport (Φ k))
    {C:ℝ} (hC:0≤C)
    (b:ℕ→ℤ→ι→SmoothSphereTests n) (c:ℕ→ℤ→ι→ℝ)
    (e v:ℕ→ℤ→ι→Fin (n+2))
    (hTest:∀i j,j∈T.F.I i→∀k∈J,IncrementComponentTest (T.F.r i j) C (b i j k) (c i j k))
    (hAngular:∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
       ProjectorVariableSpatialPair T d):
    let Q:=P.filtered (show 0<n by omega)
    let Err i j k (q:V):= (T.F.chi i j q*(deriv (Φ k) (Q.f i q)-(Φ k) (Q.f i q)/(Q.f i q)))•
      surfaceGradient (Q.M i) (Q.f i) q
    Tendsto (fun i=>(∑j∈T.F.I i,∑k∈J,
      (|(∫q,⟪Err i j k q,incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector (e i j k))
          (fun _=>coordinateVector (v i j k)) (gradient (b i j k).val) q⟫_ℝ∂Q.area i)|+
       |(∫q,incrementScalarDivTest (b i j k).val (coordinateVector (v i j k)) q*
          ⟪Err i j k q,coordinateVector (e i j k)⟫_ℝ∂Q.area i)|)^2)/P.σ i) atTop (𝓝 0):=by
  intro Q Err
  let E i j k:ℝ:=
      (|(∫q,⟪Err i j k q,incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector (e i j k))
          (fun _=>coordinateVector (v i j k)) (gradient (b i j k).val) q⟫_ℝ∂Q.area i)|+
       |(∫q,incrementScalarDivTest (b i j k).val (coordinateVector (v i j k)) q*
          ⟪Err i j k q,coordinateVector (e i j k)⟫_ℝ∂Q.area i)|)^2
  have h k (hk:k∈J):Tendsto (fun i=>(∑j∈T.F.I i,E i j k)/P.σ i) atTop (𝓝 0):=
    selected_projectorVariable_actual_component_error T (Φ k) (hΦ k hk) (hc k hk) hC
      (fun i j=>b i j k) (fun i j=>c i j k) (fun i j=>e i j k) (fun i j=>v i j k)
      (fun i j hj=>hTest i j hj k hk) hAngular
  have hT:=tendsto_finsetSum J h
  change Tendsto (fun i=>(∑j∈T.F.I i,∑k∈J,E i j k)/P.σ i) atTop (𝓝 0)
  have hT':Tendsto (fun i=>∑k∈J,(∑j∈T.F.I i,E i j k)/P.σ i) atTop (𝓝 0):=by
    simpa only [Finset.sum_const_zero] using hT
  apply hT'.congr
  intro i
  rw [Finset.sum_comm (s:=T.F.I i) (t:=J),Finset.sum_div]

end YauGap.Rotation
