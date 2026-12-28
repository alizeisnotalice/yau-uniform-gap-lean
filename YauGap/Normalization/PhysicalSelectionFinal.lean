module

public import YauGap.Normalization.PhysicalSelectionMasked
public import YauGap.Normalization.PhysicalSelectionUnmasked

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent
open YauGap.Normal YauGap.Intrinsic YauGap.Frequency YauGap.Spectral YauGap.Hodge

namespace YauGap.Normalization

variable {n : ℕ}

theorem SelectedPhysicalData.liftTail {M : ℕ→Set (E (n+2))} {hM : ∀i,Hypersurface (M i)}
    {N:ℕ} (P : SelectedPhysicalData (fun i=>M (i+N)) (fun i=>hM (i+N))) :
    Nonempty (SelectedPhysicalData M hM) :=
  ⟨⟨fun i=>P.k i+N,fun a b hab=>Nat.add_lt_add_right (P.hk hab) _,P.κ,P.σ,P.hκ,P.hσ,
    P.u,P.H,P.sigma_zero,P.central_mass,P.defect_zero,P.mean_zero,P.reflection_zero,
    P.majorant,P.majorant_bounded,P.tail,P.majorant_tail,P.branch⟩⟩

/-- With failure of the fixed-dimensional gap as the only sequence premise,
perform the actual low-band selection, prebulk trace bounds, and the
masked/unmasked dichotomy, maintaining one identical selected subsequence. -/
theorem exists_actual_selected_physical_data (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀i,Hypersurface (M i))
    (hlim : Tendsto (fun i=>firstRayleighValue (M i)) atTop (𝓝 ((n:ℝ)/2))) :
    Nonempty (SelectedPhysicalData M hM) := by
  obtain ⟨N,s,u,r,hr,hs,hMass,hLap,hDef,hRef,hRes,⟨E₀,hE,hEbd⟩,hs₀,hTail⟩ :=
    physical_preselection_from_rayleigh hn M hM hlim
  let M₀ i := M (i+N)
  let hM₀ i := hM (i+N)
  let F i := ∫ x,|(u i).value x|∂areaProbability (M₀ i)
  have hF (i:ℕ) : 0≤F i := integral_nonneg fun _=>abs_nonneg _
  by_cases hFreq : ∃ d:ℝ,0<d ∧ ∃ᶠ i in atTop,d≤F i
  · obtain ⟨d,hd,hfreq⟩ := hFreq
    obtain ⟨P⟩ := physical_selected_unmasked hn M₀ hM₀ u s hs hs₀ (fun i=>(hMass i).2)
      (fun i=>(hMass i).1) hDef hRef hd hfreq
    exact P.liftTail
  · have hMean : Tendsto F atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hNot : ¬∃ᶠ i in atTop,ε≤F i := fun h=>hFreq ⟨ε,hε,h⟩
      have hE : ∀ᶠ i in atTop,¬ε≤F i := not_frequently.mp hNot
      filter_upwards [hE] with i hi
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (hF i)]
      exact lt_of_not_ge hi
    obtain ⟨P⟩ := physical_selected_masked hn M₀ hM₀ u r (fun i=>(hr i).continuous)
      s hs (fun i=>(hMass i).2) hLap hE hEbd hRes hMean hRef hTail
    exact P.liftTail

/-- Exact centered bulk limit for either branch of the actual selection. -/
theorem SelectedPhysicalData.hodge_bulk {M : ℕ→Set (E (n+2))} {hM : ∀i,Hypersurface (M i)}
    (P : SelectedPhysicalData M hM) (hn:0<n) :
    Tendsto (fun i=>(P.κ i/Real.sqrt (P.σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM (P.k i)) ((filterJ (hM (P.k i)) hn
       (div_pos (P.hσ i) (P.hκ i)) (P.u i)).vec (hM (P.k i)))).val‖) atTop (𝓝 0) := by
  rcases P.branch with ⟨K,hK,hNorm⟩|⟨L,hL,hVal,hDec⟩
  · exact unmasked_filtered_hodge_bulk hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
      P.u P.κ P.σ P.hκ P.hσ hK hNorm P.defect_zero
  · exact masked_filtered_hodge_bulk hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
      P.u P.κ P.σ P.hκ P.hσ L hL hVal hDec

end YauGap.Normalization
