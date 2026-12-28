module

public import YauGap.Normalization.PhysicalSelectionFinal

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent
open YauGap.Normal YauGap.Intrinsic YauGap.Frequency YauGap.Spectral YauGap.Hodge

namespace YauGap.Normalization

variable {n : ℕ} {M : ℕ→Set (E (n+2))} {hM : ∀i,Hypersurface (M i)}

/-- Exact companion centered bulk limit: shift one gives F, the charge
of the neighboring continuous extension W_j. -/
theorem SelectedPhysicalData.hodge_bulk_F (P : SelectedPhysicalData M hM) (hn:0<n) :
    Tendsto (fun i=>(P.κ i/Real.sqrt (P.σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM (P.k i)) ((filterF (hM (P.k i)) hn
       (div_pos (P.hσ i) (P.hκ i)) (P.u i)).vec (hM (P.k i)))).val‖) atTop (𝓝 0) := by
  rcases P.branch with ⟨K,hK,hNorm⟩|⟨L,hL,hVal,hDec⟩
  · have h := normalizedFilterChain_bulk_zero hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
      P.u P.κ P.σ P.hκ P.hσ hK hNorm P.defect_zero (shift:=1) (by omega) (by omega)
    have ha : (((n:ℤ)+8+1-1).toNat)=n+8 := by omega
    have hb : (((n:ℤ)+8-1+1).toNat)=n+8 := by omega
    simpa only [ha,hb,filterF] using h
  · exact physicalFilter_maskedBulk_centered hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
      P.u P.κ P.σ P.hκ P.hσ (n+8) (n+8) (n+7) L hL hVal hDec

/-- The literal chosen filtered sequence on the actual selected surfaces. -/
def SelectedPhysicalData.filtered (P : SelectedPhysicalData M hM) (hn:0<n) :=
  filteredPhysicalSequence hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
    P.u P.κ P.σ P.hκ P.hσ

/-- Actual Hodge identity on the selected subsequence, without any
additional selection, small-bulk, or approximate-test premise. -/
theorem SelectedPhysicalData.piecewise_hodge (P : SelectedPhysicalData M hM) (hn:0<n)
    (V : ℕ→Bool→LocalAmbient n→LocalAmbient n)
    (hV : ∀ i s,ContDiff ℝ ∞ (V i s))
    (hCommon : ∀ i y,y∈M (P.k i)→surfaceTangent (M (P.k i)) y (radialTangentField (V i false) y)=
      surfaceTangent (M (P.k i)) y (radialTangentField (V i true) y))
    {C : ℝ} (hC : 0≤C)
    (hTraceBound : ∀ i,P.κ i*‖surfaceTangentFieldL2 (hM (P.k i)) (V i false) (hV i false)‖^2≤C)
    (hValueBound : ∀ i,P.σ i*(∫ y,‖glueSphereRegions (M (P.k i))
      ((P.filtered hn).c i) (fun s=>radialTangentField (V i s)) y‖^2 ∂sphereVolume n)≤C)
    (hExteriorBound : ∀ i,P.σ i*(∫ y,glueSphereRegions (M (P.k i))
      ((P.filtered hn).c i) (fun s=>exteriorEnergy (V i s)) y ∂sphereVolume n)≤C) :
    let Q := P.filtered hn
    Tendsto (fun i=>(∫ q,⟪surfaceGradient (M (P.k i)) (Q.a i) q,
      surfaceTangent (M (P.k i)) q (radialTangentField (V i false) q)⟫_ℝ∂Q.area i)-
      ((n:ℝ)/2)*P.σ i*(∫ q,⟪glueSphereRegions (M (P.k i)) (Q.c i)
        (roundGradient∘(Q.A i).chambers) q,glueSphereRegions (M (P.k i)) (Q.c i)
          (fun s=>radialTangentField (V i s)) q⟫_ℝ∂sphereVolume n)) atTop (𝓝 0) :=
  filtered_physical_hodge_piecewise_literal hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
    P.u P.κ P.σ P.hκ P.hσ V hV hCommon hC hTraceBound hValueBound hExteriorBound
    P.defect_zero P.reflection_zero (P.hodge_bulk hn)

end YauGap.Normalization
