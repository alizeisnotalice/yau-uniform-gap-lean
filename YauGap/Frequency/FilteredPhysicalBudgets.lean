module

public import YauGap.Frequency.PhysicalFilteredEnergy
public import YauGap.Frequency.FilteredPhysicalSequence

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry Limit

variable {n : ℕ} {M : Set (E (n+2))}

theorem scaled_surface_difference_triangle_sq (hM : Hypersurface M)
    {κ : ℝ} (hκ : 0≤κ) (u v w : SmoothPhysicalTrace n) :
    let μ := ENNReal.ofReal κ•surfaceMeasure M
    (∫ q,(u.value q-v.value q)^2∂μ)≤
      2*((∫ q,(u.value q-w.value q)^2∂μ)+(∫ q,(v.value q-w.value q)^2∂μ)) := by
  dsimp only
  rw [actual_scaled_surface_sub_sq hM hκ,actual_scaled_surface_sub_sq hM hκ,
    actual_scaled_surface_sub_sq hM hκ]
  have h : ‖u.vec hM-v.vec hM‖≤‖u.vec hM-w.vec hM‖+‖v.vec hM-w.vec hM‖ := by
    have hh := norm_sub_le (u.vec hM-w.vec hM) (v.vec hM-w.vec hM)
    rw [show u.vec hM-w.vec hM-(v.vec hM-w.vec hM)=u.vec hM-v.vec hM by abel] at hh
    exact hh
  have hSq : ‖u.vec hM-v.vec hM‖^2≤
      2*(‖u.vec hM-w.vec hM‖^2+‖v.vec hM-w.vec hM‖^2) := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
    nlinarith [sq_nonneg (‖u.vec hM-w.vec hM‖-‖v.vec hM-w.vec hM‖)]
  have hRes := mul_le_mul_of_nonneg_left hSq hκ
  convert hRes using 1 <;> ring

/-- Intrinsic H¹ convergence of each actual fixed filter to its own
input, in the simultaneously renormalized area measure. -/
theorem physicalFilter_H1_difference_tendsto (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀ i,0<t i) (hκ : ∀ i,0<κ i)
    (u : ℕ→SmoothPhysicalTrace n) {p a b : ℕ} (hab : a+b=2*p)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (t i) (u i).value (u i).smooth.continuous) atTop (𝓝 0)) :
    let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
    Tendsto (fun i=>∫ q,‖surfaceGradient (M i) ((v i).difference (u i)).value q‖^2
      ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M i))) atTop (𝓝 0) := by
  let μ i := ENNReal.ofReal (κ i)•surfaceMeasure (M i)
  let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
  have hV := physicalFilter_scaled_defect_tendsto hn M hM t κ ht hκ u p a b hDef
  have hErr := physicalFilter_scaled_error_tendsto hn M hM t κ ht (fun i=>(hκ i).le) u hab hRef
  dsimp only
  apply squeeze_zero (fun i=>integral_nonneg fun _=>sq_nonneg _)
    (fun i=>physical_difference_H1_bound (hM i) hn (hκ i) (v i) (u i))
  simpa only [zero_add,mul_zero] using
    (((hV.add hDef).const_mul 2).add (hErr.const_mul ((n:ℝ)/2)))

theorem physicalFilters_H1_difference_tendsto (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀ i,0<t i) (hκ : ∀ i,0<κ i)
    (u : ℕ→SmoothPhysicalTrace n) {p a b c d : ℕ} (hab : a+b=2*p) (hcd : c+d=2*p)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (t i) (u i).value (u i).smooth.continuous) atTop (𝓝 0)) :
    let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
    let w i := physicalFilter (hM i) hn (ht i) p c d (u i)
    Tendsto (fun i=>∫ q,‖surfaceGradient (M i) ((v i).difference (w i)).value q‖^2
      ∂(ENNReal.ofReal (κ i)•surfaceMeasure (M i))) atTop (𝓝 0) := by
  let μ i := ENNReal.ofReal (κ i)•surfaceMeasure (M i)
  let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
  let w i := physicalFilter (hM i) hn (ht i) p c d (u i)
  have hV := physicalFilter_scaled_defect_tendsto hn M hM t κ ht hκ u p a b hDef
  have hW := physicalFilter_scaled_defect_tendsto hn M hM t κ ht hκ u p c d hDef
  have hEv := physicalFilter_scaled_error_tendsto hn M hM t κ ht (fun i=>(hκ i).le) u hab hRef
  have hEw := physicalFilter_scaled_error_tendsto hn M hM t κ ht (fun i=>(hκ i).le) u hcd hRef
  have hErr : Tendsto (fun i=>∫ q,((v i).value q-(w i).value q)^2∂μ i) atTop (𝓝 0) := by
    apply squeeze_zero (fun i=>integral_nonneg fun _=>sq_nonneg _)
      (fun i=>scaled_surface_difference_triangle_sq (hM i) (hκ i).le (v i) (w i) (u i))
    simpa only [zero_add,mul_zero,v,w,μ] using (hEv.add hEw).const_mul 2
  dsimp only
  apply squeeze_zero (fun i=>integral_nonneg fun _=>sq_nonneg _)
    (fun i=>physical_difference_H1_bound (hM i) hn (hκ i) (v i) (w i))
  simpa only [zero_add,mul_zero] using
    (((hV.add hW).const_mul 2).add (hErr.const_mul ((n:ℝ)/2)))

/-- The true filtered physical sequence already has the exact vanishing
cross-Reilly budget required by the downstream selection record,
as a consequence of the normalized input defect. -/
theorem filteredPhysicalSequence_reilly_zero (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0)) :
    let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
    Tendsto (fun i=>P.κ i*thresholdForm (P.M i) (P.a i) (P.f i)) atTop (𝓝 0) := by
  exact physical_filtered_cross_tendsto hn M hM (fun i=>σ i/κ i) κ
    (fun i=>div_pos (hσ i) (hκ i)) hκ u (n+8) (n+9) (n+8)
    (b:=n+7) (d:=n+8) (by omega) (by omega) hDef

end YauGap.Frequency
