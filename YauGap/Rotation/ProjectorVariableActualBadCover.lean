module

public import YauGap.Rotation.ProjectorVariableActualCutoff

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual variance-selected bad union has vanishing selected gradient
energy. The pair expense is computed on the original doubled balls L, the
cutoff on slightly larger S. Neither the bad cost, cross estimate nor cutoff
energy is an input. -/
theorem selected_projectorVariable_badCover {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n)
    {ι:Type*} (I:ℕ → Finset ι) (L S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (rMax:ℕ → ℝ)
    (p:ℕ → ι → V → ℝ) (hp:∀i j,ContDiff ℝ ∞ (p i j))
    (bad:ℕ → Set V) (hBad:∀i,MeasurableSet (bad i)) (N:ℕ)
    {η Pair B Cut Comp Vol Mass F:ℝ}
    (hη:0<η) (hPair:0≤Pair) (hB:0≤B) (hCut:0≤Cut) (hComp:0≤Comp)
    (hVol:0≤Vol) (hMass:0≤Mass) (hF:0≤F)
    (hr:∀i j,j∈I i → r i j∈Ioc (0:ℝ) 1)
    (hrMax:∀i j,j∈I i → r i j≤rMax i) (hMax:Tendsto rMax atTop (𝓝 0))
    (hS:∀i j,j∈I i → IsClosed (S i j))
    (hSupp:∀i j,j∈I i → tsupport (p i j)⊆S i j)
    (hN:∀i q,((I i).filter fun j=>q∈S i j).card≤N)
    (hCompR:∀i j,j∈I i → ∀k∈I i,∀q∈S i j∩S i k,r i j≤Comp*r i k)
    (hBump:∀i j,j∈I i → ∀q∈S i j,‖fderiv ℝ (p i j) q‖≤Cut/r i j ∧
      ‖fderiv ℝ (fderiv ℝ (p i j)) q‖≤Cut/(r i j)^2)
    (hRange:∀i j,j∈I i → ∀q,0≤p i j q)
    (hCover:∀i,∀q∈bad i,∃j∈I i,p i j q=1)
    (hVolS:∀i j,j∈I i → (sphereVolume n).real (S i j)≤Vol*(r i j)^(n+1)) :
    let Q:=P.filtered hn
    let PMat i:=projectorVariableMatrix (Q.M i) (Q.c i)
    (∀i j,j∈I i → η*(P.σ i/r i j)*(r i j)^n≤projectorVariance ((Q.area i).restrict (L i j)) (PMat i)) → 
    (∀i,∑ j∈I i,(∫ x in L i j,∫ y in L i j,‖PMat i x-PMat i y‖^2∂Q.area i∂Q.area i)/
      (P.σ i*(r i j)^(n+1))≤Pair) → 
    (∀i j,j∈I i → (Q.area i).real (S i j)≤Mass*(P.σ i*(r i j)^n/r i j)) → 
    (∀i q,q∈Q.M i → q∈⋃ j∈I i,S i j → |Q.f i q|≤B) → 
    (∀i,(∫ q in ⋃ j∈I i,S i j,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i)≤F) → 
    (∀i j,j∈I i → ∀s q,q∈S i j → q∈region (Q.M i) (Q.c i) s → 
      |(Q.B i).chambers s q|≤B ∧ ‖roundGradient ((Q.B i).chambers s) q‖≤B/r i j) → 
    Tendsto (fun i=>∫ q in bad i,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) atTop (𝓝 0) := by
  intro Q PMat hBadVar hPairSum hMassS hFval hFgrad hMult
  have hCost i : ∑ j∈I i,P.σ i*(r i j)^n/(r i j)^3≤(2/η^2)*Pair := by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    exact projectorVariable_actual_bad_cost (Q.hM i) (Q.hc i) (Q.area i) (I i) (L i) (r i)
      (P.hσ i) hη (fun j hj=>(hr i j hj).1) (hBadVar i) (hPairSum i)
  obtain ⟨D,hD,ψ,hψ,hR,hOne,hSupport,hDer⟩:=projectorVariable_actual_union_cutoff I p S r bad N
    hCut hComp hp (fun i j hj=>(hr i j hj).1) hS hSupp hN hCompR hBump hRange hCover
  exact selected_projectorVariable_discarded_energy P hn I S r rMax ψ hψ bad hBad
    hB hD hVol hMass (show 0≤(2/η^2)*Pair by positivity) hF
    (fun i j hj=>(hS i j hj).measurableSet) hr hrMax hMax hR hOne hSupport hCost hVolS hDer
    hMassS hFval hFgrad hMult

end YauGap.Rotation
