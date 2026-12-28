module
public import YauGap.Hodge.ActualProductTestProfileFamily
public import YauGap.Normalization.SelectedPhysicalHodge
public import YauGap.Frequency.PhysicalHodgeIntegral

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Normalization YauGap.Frequency YauGap.Resolvent
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Genuine actual selected-sequence Hodge test against the literal finite
weak product fields, permitting a different finite index type at each
surface. The fixed-surface approximation and all uniform smooth budgets
are derived from the given physical bounds, not assumed. -/
theorem actualProduct_selected_hodge {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (ι:ℕ→Type*) [∀i,Fintype (ι i)]
    (a b:∀i,ι i→V→ℝ)
    (A:∀i j,ActualProductWeakCoefficientData (M (P.k i)) (a i j))
    (K:∀i,ι i→ℝ≥0)(hB:∀i j,LipschitzOnWith (K i j) (b i j) (unitSphere n))
    {C:ℝ}(hC:0≤C)
    (hTrace:∀i,P.κ i*(∫x,‖actualProductTrace (M (P.k i)) (a i) (b i) x‖^2 ∂surfaceMeasure (M (P.k i)))≤C)
    (hValue:∀i,P.σ i*(∫x,‖actualProductForm (a i) (b i) x‖^2 ∂sphereVolume n)≤C)
    (hExterior:∀i,P.σ i*(∫x,actualProductExteriorEnergy (a i) (b i) x ∂sphereVolume n)≤C):
    let Q:=P.filtered hn
    Tendsto (fun i=>(∫x,⟪surfaceGradient (M (P.k i)) (Q.a i) x,
      actualProductTrace (M (P.k i)) (a i) (b i) x⟫_ℝ ∂Q.area i)-
      ((n:ℝ)/2)*P.σ i*(∫x,⟪glueSphereRegions (M (P.k i)) (Q.c i)
        (roundGradient∘(Q.A i).chambers) x,actualProductForm (a i) (b i) x⟫_ℝ ∂sphereVolume n)) atTop (𝓝 0):=by
  dsimp only
  let Q:=P.filtered hn
  have hA (i:ℕ):=actualProduct_weak_form_sphere_physical (hM (P.k i)) (Q.hc i) (a i) (b i)
    (A i) (K i) (hB i) (P.hκ i) (P.hσ i) hC (hTrace i) (hValue i) (hExterior i)
  choose Fv hV ζ η hζ hη hζL hηL hBd hZ hBulk using hA
  have hC':0≤actualTangentialApproxBudget n C:=by unfold actualTangentialApproxBudget;positivity
  exact filtered_physical_hodge_literal_integrals hn (fun i=>M (P.k i)) (fun i=>hM (P.k i)) P.u P.κ P.σ
    P.hκ P.hσ η ζ (fun i=>actualProductTrace (M (P.k i)) (a i) (b i)) (fun i=>actualProductForm (a i) (b i))
    hη hζ Fv hV hηL hζL hC' hBd hZ hBulk P.defect_zero P.reflection_zero (P.hodge_bulk hn)

end YauGap.Hodge
