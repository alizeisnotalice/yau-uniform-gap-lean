module

public import YauGap.Hodge.GlobalTangentialApproxPhysical
public import YauGap.Frequency.PhysicalHodgeIntegral
public import YauGap.Frequency.PhysicalPrebulkChain
public import YauGap.Frequency.PhysicalMaskedBulk

/-! # Actual piecewise Hodge tests on the same selected physical sequence -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic
open YauGap.Resolvent YauGap.Frequency YauGap.Normal YauGap.Intrinsic
open YauGap.Normalization

namespace YauGap.Hodge

variable {n : ℕ}

/-- Piecewise globally smooth test fields with common tangential trace:
the approximation inputs of the physical Hodge test are produced by the
fixed-surface collar construction. The two physical measures and the
original chosen filtered sequence are unchanged. -/
theorem filtered_physical_hodge_piecewise_literal (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (V : ℕ→Bool→LocalAmbient n→LocalAmbient n)
    (hV : ∀ i s,ContDiff ℝ ∞ (V i s))
    (hCommon : ∀ i y,y∈M i→surfaceTangent (M i) y (radialTangentField (V i false) y)=
      surfaceTangent (M i) y (radialTangentField (V i true) y))
    {C : ℝ} (hC : 0≤C)
    (hTraceBound : ∀ i,κ i*‖surfaceTangentFieldL2 (hM i) (V i false) (hV i false)‖^2≤C)
    (hValueBound : ∀ i,σ i*(∫ y,‖glueSphereRegions (M i)
      ((filteredPhysicalSequence hn M hM u κ σ hκ hσ).c i)
      (fun s=>radialTangentField (V i s)) y‖^2 ∂sphereVolume n)≤C)
    (hExteriorBound : ∀ i,σ i*(∫ y,glueSphereRegions (M i)
      ((filteredPhysicalSequence hn M hM u κ σ hκ hσ).c i)
      (fun s=>exteriorEnergy (V i s)) y ∂sphereVolume n)≤C)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (σ i/κ i) (u i).value (u i).smooth.continuous) atTop (𝓝 0))
    (hW : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)).vec (hM i))).val‖) atTop (𝓝 0)) :
    let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
    Tendsto (fun i=>(∫ q,⟪surfaceGradient (M i) (P.a i) q,
      surfaceTangent (M i) q (radialTangentField (V i false) q)⟫_ℝ∂P.area i)-
      ((n:ℝ)/2)*σ i*(∫ q,⟪glueSphereRegions (M i) (P.c i)
        (roundGradient∘(P.A i).chambers) q,glueSphereRegions (M i) (P.c i)
          (fun s=>radialTangentField (V i s)) q⟫_ℝ∂sphereVolume n)) atTop (𝓝 0) := by
  classical
  let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
  let α i := surfaceTangentFieldL2 (hM i) (V i false) (hV i false)
  let αfield i q := surfaceTangent (M i) q (radialTangentField (V i false) q)
  let ζfield i := glueSphereRegions (M i) (P.c i) (fun s=>radialTangentField (V i s))
  have hApprox (i : ℕ) := exists_globalTangentialSmoothApprox_physical (hM i) (P.hc i)
    (V i) (hV i) (hCommon i) (hκ i) (hσ i) hC (hTraceBound i) (hValueBound i) (hExteriorBound i)
  choose A hA ζ hζ hTrace hVol hB hZ hBulk using hApprox
  have hα (i : ℕ) : (α i : LocalAmbient n→LocalAmbient n)=ᵐ[surfaceMeasure (M i)] αfield i :=
    surfaceTangentFieldL2_ae (hM i) (V i false) (hV i false)
  have hT (i : ℕ) : Tendsto (fun m=>surfaceTangentFieldL2 (hM i) (A i m) (hA i m)) atTop (𝓝 (α i)) := by
    exact tendsto_const_nhds.congr (fun m=>(hTrace i m).symm)
  have hK : 0≤actualTangentialApproxBudget n C := by
    unfold actualTangentialApproxBudget
    positivity
  exact filtered_physical_hodge_literal_integrals hn M hM u κ σ hκ hσ α ζ αfield ζfield
    hα hζ A hA hT hVol hK hB hZ hBulk hDef hRef hW

/-- Unmasked branch: the actual finite normal chain supplies the centered
bulk hypothesis, with shift two giving exactly the selected J filter. -/
theorem unmasked_filtered_hodge_bulk (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    {K : ℝ} (hK : 0≤K) (hNorm : ∀ i,Real.sqrt (κ i)*‖(u i).vec (hM i)‖≤K)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0)) :
    Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)).vec (hM i))).val‖) atTop (𝓝 0) := by
  have h := normalizedFilterChain_bulk_zero hn M hM u κ σ hκ hσ hK hNorm hDef
    (shift:=2) (by norm_num) (by norm_num)
  have ha : (((n:ℤ)+8+2-1).toNat)=n+9 := by omega
  have hb : (((n:ℤ)+8-2+1).toNat)=n+7 := by omega
  simpa only [ha,hb,filterJ] using h

/-- Masked branch: use the actual bounded chamber extension and the
vanishing scaled supremum budget, again for exactly the selected J. -/
theorem masked_filtered_hodge_bulk (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (L : ℕ→ℝ) (hL : ∀ i,0≤L i) (hValue : ∀ i q,q∈M i→|(u i).value q|≤L i)
    (hDecay : Tendsto (fun i=>σ i*(L i)^2) atTop (𝓝 0)) :
    Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)).vec (hM i))).val‖) atTop (𝓝 0) := by
  exact physicalFilter_maskedBulk_centered hn M hM u κ σ hκ hσ (n+8) (n+9) (n+6) L hL hValue hDecay

end YauGap.Hodge
