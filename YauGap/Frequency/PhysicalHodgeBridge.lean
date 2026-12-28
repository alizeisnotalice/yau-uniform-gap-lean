module

public import YauGap.Frequency.FilteredPhysicalBudgets
public import YauGap.Hodge.PhysicalHodgeFinal

/-! # Hodge testing for the exact same selected physical filter chain -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry Harmonic Limit

variable {n : ℕ} {M : Set (E (n+2))}

theorem embed_centeredPhysicalTest_val (hM : Hypersurface M) (u : SmoothPhysicalTrace n)
    (hu : u.vec hM∈centered hM) :
    (embed hM (centeredPhysicalTest hM u)).val=u.vec hM := by
  rw [embed_centeredPhysicalTest]
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_,hu⟩:centered hM))

theorem actual_filtered_embed_val (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a : ℕ) {b : ℕ} (hb : 0<b)
    (u : SmoothPhysicalTrace n) :
    let v := physicalFilter hM hn ht p a b u
    (embed hM (centeredPhysicalTest hM v)).val=v.vec hM :=
  embed_centeredPhysicalTest_val hM _ (physicalFilter_centered hM hn ht p a hb u)

theorem centeredPhysicalTest_adjacent_norm_sq (hM : Hypersurface M)
    (v w : SmoothPhysicalTrace n) (hv : v.vec hM∈centered hM) (hw : w.vec hM∈centered hM)
    {κ : ℝ} (hκ : 0≤κ) :
    (Real.sqrt κ*‖embed hM (centeredPhysicalTest hM v-centeredPhysicalTest hM w)‖)^2=
      ∫ q,(v.value q-w.value q)^2∂(ENNReal.ofReal κ•surfaceMeasure M) := by
  rw [actual_scaled_surface_sub_sq hM hκ,mul_pow,Real.sq_sqrt hκ,map_sub]
  change κ*‖(embed hM (centeredPhysicalTest hM v)).val-(embed hM (centeredPhysicalTest hM w)).val‖^2=_
  rw [embed_centeredPhysicalTest_val hM v hv,embed_centeredPhysicalTest_val hM w hw]

theorem physicalFilter_pair_root_error_tendsto (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀ i,0<t i) (hκ : ∀ i,0<κ i)
    (u : ℕ→SmoothPhysicalTrace n) {p a b c d : ℕ} (hab : a+b=2*p) (hcd : c+d=2*p)
    (hb : 0<b) (hd : 0<d)
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (t i) (u i).value (u i).smooth.continuous) atTop (𝓝 0)) :
    let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
    let w i := physicalFilter (hM i) hn (ht i) p c d (u i)
    Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i)
      (centeredPhysicalTest (hM i) (v i)-centeredPhysicalTest (hM i) (w i))‖) atTop (𝓝 0) := by
  let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
  let w i := physicalFilter (hM i) hn (ht i) p c d (u i)
  let μ i := ENNReal.ofReal (κ i)•surfaceMeasure (M i)
  have hv := physicalFilter_scaled_error_tendsto hn M hM t κ ht (fun i=>(hκ i).le) u hab hRef
  have hw := physicalFilter_scaled_error_tendsto hn M hM t κ ht (fun i=>(hκ i).le) u hcd hRef
  have hErr : Tendsto (fun i=>∫ q,((v i).value q-(w i).value q)^2∂μ i) atTop (𝓝 0) := by
    apply squeeze_zero (fun i=>integral_nonneg fun _=>sq_nonneg _)
      (fun i=>scaled_surface_difference_triangle_sq (hM i) (hκ i).le (v i) (w i) (u i))
    simpa only [zero_add,mul_zero,v,w,μ] using (hv.add hw).const_mul 2
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hErr
  rw [Real.sqrt_zero] at h
  apply h.congr
  intro i
  change Real.sqrt (∫ q,((v i).value q-(w i).value q)^2∂μ i)=_
  rw [←centeredPhysicalTest_adjacent_norm_sq (hM i) (v i) (w i)
    (physicalFilter_centered (hM i) hn (ht i) p a hb (u i))
    (physicalFilter_centered (hM i) hn (ht i) p c hd (u i)) (hκ i).le,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]

theorem physicalFilter_pair_cross_test_tendsto (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (t κ : ℕ→ℝ) (ht : ∀ i,0<t i) (hκ : ∀ i,0<κ i)
    (u : ℕ→SmoothPhysicalTrace n) (p a b c d : ℕ)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0)) :
    let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
    let w i := physicalFilter (hM i) hn (ht i) p c d (u i)
    Tendsto (fun i=>κ i*B (hM i) (centeredPhysicalTest (hM i) (v i))
      (centeredPhysicalTest (hM i) (w i))) atTop (𝓝 0) := by
  let v i := physicalFilter (hM i) hn (ht i) p a b (u i)
  let w i := physicalFilter (hM i) hn (ht i) p c d (u i)
  let μ i := ENNReal.ofReal (κ i)•surfaceMeasure (M i)
  have hv := physicalFilter_scaled_defect_tendsto hn M hM t κ ht hκ u p a b hDef
  have hw := physicalFilter_scaled_defect_tendsto hn M hM t κ ht hκ u p c d hDef
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun i=>norm_nonneg _)
    (g:=fun i=>(centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (v i).value+
      centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (w i).value)/2)
  · intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hκ i),
      ←centeredPhysicalTest_scaled_defect (hM i) (hκ i),
      ←centeredPhysicalTest_scaled_defect (hM i) (hκ i)]
    have h := mul_le_mul_of_nonneg_left (B_cross_abs_le_sum (hM i) hn
      (centeredPhysicalTest (hM i) (v i)) (centeredPhysicalTest (hM i) (w i))) (hκ i).le
    convert h using 1 <;> ring
  · simpa only [zero_add,zero_div,μ,v,w] using (hv.add hw).div_const 2

/-- Exact filtered sequence receiver for the physical Hodge dual identity.
The five surface hypotheses of the abstract sequence result are proved
here from the single normalized input defect and reflection error.
The centered bulk limit and geometric test energy remain explicitly
the upstream analytic inputs. -/
theorem filtered_physical_hodge_sequence (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (V : ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i,ContDiff ℝ ∞ (V i))
    {C : ℝ} (hC : 0≤C)
    (hBudget : ∀ i,physicalHodgeBudget (hM i) (κ i) (σ i) (hV i)≤C)
    (hZ : ∀ i,Real.sqrt (σ i*(∫ q,exteriorEnergy (V i) q ∂sphereVolume n))≤C)
    (hBulk : ∀ i,Real.sqrt (σ i)*‖oneFormValueL2 n (oneFormJetL2 (V i) (hV i))‖≤C)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (σ i/κ i) (u i).value (u i).smooth.continuous) atTop (𝓝 0))
    (hW : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)).vec (hM i))).val‖) atTop (𝓝 0)) :
    let j i := filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
    let f i := filterF (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
    Tendsto (fun i=>κ i*⟪(centeredPhysicalTest (hM i) (j i)).val.snd,
      surfaceTangentFieldL2 (hM i) (V i) (hV i)⟫_ℝ-
      ((n:ℝ)/2)*σ i*⟪sphereGradientVolume n
        (spherePoissonJet (hM i) ((κ i/σ i) • (f i).vec (hM i))),
        oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ) atTop (𝓝 0) := by
  let t i := σ i/κ i
  have ht (i : ℕ) : 0<t i := div_pos (hσ i) (hκ i)
  let K i := filterK (hM i) hn (ht i) (u i)
  let J i := filterJ (hM i) hn (ht i) (u i)
  let F i := filterF (hM i) hn (ht i) (u i)
  let k i := centeredPhysicalTest (hM i) (K i)
  let j i := centeredPhysicalTest (hM i) (J i)
  let f i := centeredPhysicalTest (hM i) (F i)
  have hKv (i : ℕ) : (embed (hM i) (k i)).val=(K i).vec (hM i) :=
    actual_filtered_embed_val (hM i) hn (ht i) (n+8) (n+10) (by omega : 0<n+6) (u i)
  have hJv (i : ℕ) : (embed (hM i) (j i)).val=(J i).vec (hM i) :=
    actual_filtered_embed_val (hM i) hn (ht i) (n+8) (n+9) (by omega : 0<n+7) (u i)
  have hFv (i : ℕ) : (embed (hM i) (f i)).val=(F i).vec (hM i) :=
    actual_filtered_embed_val (hM i) hn (ht i) (n+8) (n+8) (by omega : 0<n+8) (u i)
  have h₁ (i : ℕ) : IsNormalPair (hM i) (embed (hM i) (k i)).val
      ((κ i/σ i) • (embed (hM i) (j i)).val) := by
    rw [hKv i,hJv i]
    exact (filtered_adjacent_pairs (hM i) hn (hκ i) (hσ i) (u i)).1
  have h₂ (i : ℕ) : IsNormalPair (hM i) (embed (hM i) (j i)).val
      ((κ i/σ i) • (embed (hM i) (f i)).val) := by
    rw [hJv i,hFv i]
    exact (filtered_adjacent_pairs (hM i) hn (hκ i) (hσ i) (u i)).2.1
  have hK : Tendsto (fun i=>κ i*B (hM i) (k i) (k i)) atTop (𝓝 0) :=
    physicalFilter_pair_cross_test_tendsto hn M hM t κ ht hκ u (n+8) (n+10) (n+6) (n+10) (n+6) hDef
  have hJ : Tendsto (fun i=>κ i*B (hM i) (j i) (j i)) atTop (𝓝 0) :=
    physicalFilter_pair_cross_test_tendsto hn M hM t κ ht hκ u (n+8) (n+9) (n+7) (n+9) (n+7) hDef
  have hCross : Tendsto (fun i=>κ i*B (hM i) (k i) (j i)) atTop (𝓝 0) :=
    physicalFilter_pair_cross_test_tendsto hn M hM t κ ht hκ u (n+8) (n+10) (n+6) (n+9) (n+7) hDef
  have hKJ : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (k i-j i)‖) atTop (𝓝 0) :=
    physicalFilter_pair_root_error_tendsto hn M hM t κ ht hκ u
      (p:=n+8) (a:=n+10) (b:=n+6) (c:=n+9) (d:=n+7)
      (by omega) (by omega) (by omega) (by omega) hRef
  have hJF : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (j i-f i)‖) atTop (𝓝 0) :=
    physicalFilter_pair_root_error_tendsto hn M hM t κ ht hκ u
      (p:=n+8) (a:=n+9) (b:=n+7) (c:=n+8) (d:=n+8)
      (by omega) (by omega) (by omega) (by omega) hRef
  have hW' : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) (embed (hM i) (j i)).val).val‖) atTop (𝓝 0) := by
    apply hW.congr
    intro i
    rw [hJv]
  have h := physical_hodge_pair_sequence_final hn M hM κ σ hκ hσ k j f h₁ h₂ V hV hC hBudget hZ hBulk
    hK hJ hCross hW' hKJ hJF
  apply h.congr
  intro i
  rw [hFv]

end YauGap.Frequency
