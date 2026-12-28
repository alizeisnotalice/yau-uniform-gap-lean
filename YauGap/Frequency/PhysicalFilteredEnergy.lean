module

public import YauGap.Frequency.PhysicalFilterCentered

/-! # Actual centered filtered cross energy and H¹ differences -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry

variable {n : ℕ} {M : Set (E (n+2))}

def SmoothPhysicalTrace.difference (u v : SmoothPhysicalTrace n) : SmoothPhysicalTrace n :=
  ⟨fun q=>u.value q-v.value q,u.smooth.sub v.smooth⟩

theorem SmoothPhysicalTrace.vec_difference (hM : Hypersurface M) (u v : SmoothPhysicalTrace n) :
    (u.difference v).vec hM=u.vec hM-v.vec hM :=
  surfaceL2_sub hM u.smooth.continuous v.smooth.continuous

theorem centeredPhysicalTest_difference (hM : Hypersurface M) (u v : SmoothPhysicalTrace n) :
    centeredPhysicalTest hM (u.difference v)=centeredPhysicalTest hM u-centeredPhysicalTest hM v := by
  apply embed_injective hM
  rw [map_sub,embed_centeredPhysicalTest,SmoothPhysicalTrace.vec_difference,map_sub,
    embed_centeredPhysicalTest,embed_centeredPhysicalTest]

theorem B_cross_abs_le_sum (hM : Hypersurface M) (hn : 0<n) (x y : testSpace hM) :
    |B hM x y| ≤ (B hM x x+B hM y y)/2 := by
  have hp := B_nonneg hM hn (x+y)
  have hm := B_nonneg hM hn (x-y)
  have hP : B hM (x+y) (x+y)=B hM x x+B hM y y+2*B hM x y :=
    Spectral.defect_add (B hM).toBilinForm (B_symm hM) x y
  have hM' : B hM (x-y) (x-y)=B hM x x+B hM y y-2*B hM x y := by
    change (B hM).toBilinForm (x-y) (x-y)=_
    simp only [map_sub,LinearMap.sub_apply]
    change B hM x x-B hM y x-(B hM x y-B hM y y)=_
    rw [B_symm hM y x]
    ring
  rw [hP] at hp
  rw [hM'] at hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem B_difference_le_sum (hM : Hypersurface M) (hn : 0<n) (x y : testSpace hM) :
    B hM (x-y) (x-y)≤2*(B hM x x+B hM y y) := by
  have h := (abs_le.mp (B_cross_abs_le_sum hM hn x y)).1
  change (B hM).toBilinForm (x-y) (x-y)≤_
  simp only [map_sub,LinearMap.sub_apply]
  change B hM x x-B hM y x-(B hM x y-B hM y y)≤_
  rw [B_symm hM y x]
  linarith

/-- The scaled true centered defect of the actual difference obeys
the quadratic form triangle bound, also when the traces have nonzero mean. -/
theorem centeredPhysical_difference_defect (hM : Hypersurface M) (hn : 0<n)
    {κ : ℝ} (hκ : 0<κ) (u v : SmoothPhysicalTrace n) :
    let μ := ENNReal.ofReal κ•surfaceMeasure M
    centeredIntrinsicDefect M μ ((n:ℝ)/2) (u.difference v).value≤
      2*(centeredIntrinsicDefect M μ ((n:ℝ)/2) u.value+
        centeredIntrinsicDefect M μ ((n:ℝ)/2) v.value) := by
  dsimp only
  rw [←centeredPhysicalTest_scaled_defect hM hκ,centeredPhysicalTest_difference,
    ←centeredPhysicalTest_scaled_defect hM hκ,←centeredPhysicalTest_scaled_defect hM hκ]
  have h := mul_le_mul_of_nonneg_left (B_difference_le_sum hM hn
    (centeredPhysicalTest hM u) (centeredPhysicalTest hM v)) hκ.le
  convert h using 1 <;> ring

/-- The intrinsic gradient cost is controlled by the two actual centered
defects and the actual scalar difference, with no total mass hypothesis. -/
theorem physical_difference_H1_bound (hM : Hypersurface M) (hn : 0<n)
    {κ : ℝ} (hκ : 0<κ) (u v : SmoothPhysicalTrace n) :
    let μ := ENNReal.ofReal κ•surfaceMeasure M
    (∫ q,‖surfaceGradient M (u.difference v).value q‖^2∂μ) ≤
      2*(centeredIntrinsicDefect M μ ((n:ℝ)/2) u.value+
        centeredIntrinsicDefect M μ ((n:ℝ)/2) v.value)+
      (n:ℝ)/2*(∫ q,(u.value q-v.value q)^2∂μ) := by
  let μ := ENNReal.ofReal κ•surfaceMeasure M
  have h := centeredPhysical_difference_defect hM hn hκ u v
  change centeredIntrinsicDefect M μ ((n:ℝ)/2) (u.difference v).value≤
    2*(centeredIntrinsicDefect M μ ((n:ℝ)/2) u.value+centeredIntrinsicDefect M μ ((n:ℝ)/2) v.value) at h
  change (∫ q,‖surfaceGradient M (u.difference v).value q‖^2∂μ)-
    (n:ℝ)/2*((∫ q,((u.difference v).value q)^2∂μ)-meanConstantMass μ (u.difference v).value)≤
    2*(centeredIntrinsicDefect M μ ((n:ℝ)/2) u.value+centeredIntrinsicDefect M μ ((n:ℝ)/2) v.value) at h
  have hMean : 0≤meanConstantMass μ (u.difference v).value := by
    unfold meanConstantMass
    positivity
  have hPos := mul_nonneg (show 0≤(n:ℝ)/2 by positivity) hMean
  change (∫ q,‖surfaceGradient M (u.difference v).value q‖^2∂μ)≤_
  change (∫ q,‖surfaceGradient M (u.difference v).value q‖^2∂μ)-
    (n:ℝ)/2*((∫ q,(u.value q-v.value q)^2∂μ)-meanConstantMass μ (u.difference v).value)≤
    2*(centeredIntrinsicDefect M μ ((n:ℝ)/2) u.value+centeredIntrinsicDefect M μ ((n:ℝ)/2) v.value) at h
  linarith

/-- Scaled Reilly cross-form convergence for the actual centered traces:
the bilinear term is not an independent upstream hypothesis. -/
theorem physical_centered_cross_bound (hM : Hypersurface M) (hn : 0<n)
    {κ : ℝ} (hκ : 0<κ) (u v : SmoothPhysicalTrace n)
    (hu : u.vec hM∈centered hM) (hv : v.vec hM∈centered hM) :
    |κ*thresholdForm M u.value v.value| ≤
      (centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) u.value+
        centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) v.value)/2 := by
  rw [←B_eq hM (centeredPhysicalTest_repr_of_centered hM u hu)
    (centeredPhysicalTest_repr_of_centered hM v hv),
    abs_mul,abs_of_pos hκ,
    ←centeredPhysicalTest_scaled_defect hM hκ,←centeredPhysicalTest_scaled_defect hM hκ]
  have h := mul_le_mul_of_nonneg_left
    (B_cross_abs_le_sum hM hn (centeredPhysicalTest hM u) (centeredPhysicalTest hM v)) hκ.le
  convert h using 1 <;> ring

theorem physical_filtered_cross_tendsto (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀ i,0<t i) (hκ : ∀ i,0<κ i)
    (u : ℕ→SmoothPhysicalTrace n) (p a c : ℕ) {b d : ℕ} (hb : 0<b) (hd : 0<d)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0)) :
    Tendsto (fun i=>κ i*thresholdForm (M i)
      (physicalFilter (hM i) hn (ht i) p a b (u i)).value
      (physicalFilter (hM i) hn (ht i) p c d (u i)).value) atTop (𝓝 0) := by
  have hA := physicalFilter_scaled_defect_tendsto hn M hM t κ ht hκ u p a b hDef
  have hB := physicalFilter_scaled_defect_tendsto hn M hM t κ ht hκ u p c d hDef
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let Q i := (centeredIntrinsicDefect (M i) (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2)
    (physicalFilter (hM i) hn (ht i) p a b (u i)).value+
    centeredIntrinsicDefect (M i) (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2)
    (physicalFilter (hM i) hn (ht i) p c d (u i)).value)/2
  have hBound (i : ℕ) : ‖κ i*thresholdForm (M i)
      (physicalFilter (hM i) hn (ht i) p a b (u i)).value
      (physicalFilter (hM i) hn (ht i) p c d (u i)).value‖≤Q i := by
    rw [Real.norm_eq_abs]
    exact physical_centered_cross_bound (hM i) hn (hκ i) _ _
      (physicalFilter_centered (hM i) hn (ht i) p a hb (u i))
      (physicalFilter_centered (hM i) hn (ht i) p c hd (u i))
  apply squeeze_zero (fun i=>norm_nonneg _) hBound
  simpa only [zero_add,zero_div,Q] using (hA.add hB).div_const 2

end YauGap.Frequency
