module

public import YauGap.Normalization.ExceptionalBandLimit
public import YauGap.Frequency.PhysicalTailTransfer
public import YauGap.Frequency.FilteredPhysicalBudgets

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Intrinsic YauGap.Resolvent YauGap.Frequency

namespace YauGap.Normalization

variable {n : ℕ} {M : ℕ→Set (E (n+2))} {hM : ∀i,Hypersurface (M i)}

/-- The actual original exception estimate for the same selected and
filtered pair j,f. No additional tail, residual or closeness input. -/
theorem SelectedPhysicalData.exceptional_band (P : SelectedPhysicalData M hM)
    (hn:0<n) {ε:ℝ} (hε:0<ε) :
    let Q := P.filtered hn
    Tendsto (fun i=>∫ x in {x | 1/4≤Q.f i x ∧ Q.f i x≤4 ∧ ε < |Q.a i x-Q.f i x|},
      ‖surfaceGradient (M (P.k i)) (Q.f i) x‖^2∂Q.area i) atTop (𝓝 0) := by
  let S i := M (P.k i)
  let hS i := hM (P.k i)
  let t i := P.σ i/P.κ i
  let ht i := div_pos (P.hσ i) (P.hκ i)
  let F i := filterF (hS i) hn (ht i) (P.u i)
  let J i := filterJ (hS i) hn (ht i) (P.u i)
  let Q := P.filtered hn
  have hmean (i:ℕ) : (∫ x,(F i).value x∂areaProbability (S i))=0 :=
    physicalFilter_mean_zero (hS i) hn (ht i) (n+8) (n+8) (b:=n+8) (by omega)
      (P.u i) (κ:=(area (S i))⁻¹) (inv_nonneg.mpr (area_pos (hS i)).le)
  have hDef := physicalFilter_scaled_defect_tendsto hn S hS t P.κ ht P.hκ P.u
    (n+8) (n+8) (n+8) P.defect_zero
  have hEv := physicalFilter_scaled_error_tendsto hn S hS t P.κ ht (fun i=>(P.hκ i).le) P.u
    (p:=n+8) (a:=n+9) (b:=n+7) (by omega) P.reflection_zero
  have hEw := physicalFilter_scaled_error_tendsto hn S hS t P.κ ht (fun i=>(P.hκ i).le) P.u
    (p:=n+8) (a:=n+8) (b:=n+8) (by omega) P.reflection_zero
  have hU : Tendsto (fun i=>∫ x,((J i).value x-(F i).value x)^2∂exceptionalArea (S i) (P.κ i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i=>integral_nonneg fun _=>sq_nonneg _)
      (fun i=>scaled_surface_difference_triangle_sq (hS i) (P.hκ i).le (J i) (F i) (P.u i))
    simpa only [zero_add,mul_zero,J,F,filterJ,filterF,S] using (hEv.add hEw).const_mul 2
  have hV := physicalFilters_H1_difference_tendsto hn S hS t P.κ ht P.hκ P.u
    (p:=n+8) (a:=n+9) (b:=n+7) (c:=n+8) (d:=n+8) (by omega) (by omega)
    P.defect_zero P.reflection_zero
  have hTail := physicalFilter_uniform_tail hn S hS t P.κ ht (fun i=>(P.hκ i).le) P.u
    P.tail (n+8) (n+8) (n+8)
  exact exceptional_band_energy_tendsto hn S hS P.κ P.hκ (fun i=>(F i).value)
    (fun i x=>(J i).value x-(F i).value x) (fun i=>(F i).smooth)
    (fun i=>(J i).smooth.sub (F i).smooth) hmean hDef hU hV
    (fun c hc=>let ⟨C,hC,hB⟩:=hTail c hc;⟨C,hC.le,hB⟩) hε

end YauGap.Normalization
