module
public import YauGap.Limit.SelectedCenterCompetitorGlobal
public import YauGap.Spectral.SelectedLiteralBands

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Spectral YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- Actual unconditional retained-center construction from the exact
already selected physical data. The narrow-band input of the earlier
receiver is discharged by the actual intrinsic band estimate. -/
theorem exists_selected_center_region_actual (P:SelectedPhysicalData M hM)(hn:0<n):
    ∃K Λ c₀ δ B:ℝ,0<K∧1≤Λ∧0<c₀∧0<δ∧0≤B∧
      ∀ᶠ i in atTop,Nonempty (ActualSelectedCenter P hn K Λ c₀ δ B i):=by
  obtain ⟨W,hW,hBands⟩:=selectedF_intrinsic_bands P hn
  exact exists_selected_center_region P hn hW (Eventually.of_forall fun i=>(hBands i).1)

/-- The same selected tail carries actual v,Z and the nonempty global
distance competitor family at every index of the tail. No new selection
of hypersurfaces or normal pairs is used; only finitely many initial
indices are discarded. -/
theorem exists_selected_center_tail_actual (P:SelectedPhysicalData M hM)(hn:2≤n)
    {δ₀:ℝ}(hδ₀:0<δ₀)(hδ₁:δ₀≤1):
    ∃K Λ c₀ δ B:ℝ,0<K∧1≤Λ∧0<c₀∧0<δ∧0≤B∧
      ∃N:ℕ,∃D:∀i:ℕ,ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B (i+N),
      ∀i,(competitors ((P.filtered (show 0<n by omega)).M (i+N)) (D i).v).Nonempty:=by
  obtain ⟨K,Λ,c₀,δ,B,hK,hΛ,hc₀,hδ,hB,hData⟩:=exists_selected_center_region_actual P (show 0<n by omega)
  have hComp:=eventually_selected_center_competitors P hn hc₀ hδ hδ₀ hδ₁ (K:=K) (Λ:=Λ) (B:=B)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hData.and hComp)
  have hD (i:ℕ):∃D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B (i+N),
      (competitors ((P.filtered (show 0<n by omega)).M (i+N)) D.v).Nonempty:=by
    obtain ⟨⟨D⟩,h⟩:=hN (i+N) (by omega)
    exact ⟨D,h D⟩
  choose D hD using hD
  exact ⟨K,Λ,c₀,δ,B,hK,hΛ,hc₀,hδ,hB,N,D,hD⟩

end YauGap.Limit
