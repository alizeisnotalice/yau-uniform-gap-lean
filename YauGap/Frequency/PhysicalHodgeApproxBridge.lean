module

public import YauGap.Frequency.PhysicalHodgeBridge
public import YauGap.Hodge.PhysicalHodgeApprox

/-! # Exact same-chain Hodge receiver for fixed-surface smooth approximations -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry Harmonic Limit

variable {n : ℕ}

/-- The approximation is taken on each of the actual selected surfaces.
All normal pairs and surface B/error limits are derived from the one
physical normalized trace. -/
theorem filtered_physical_hodge_approx_sequence (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (α : (i:ℕ)→VectorL2 (M i)) (ζ : ℕ→Lp (LocalAmbient n) 2 (sphereVolume n))
    (V : ℕ→ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i m,ContDiff ℝ ∞ (V i m))
    (hTrace : ∀ i,Tendsto (fun m=>surfaceTangentFieldL2 (hM i) (V i m) (hV i m)) atTop (𝓝 (α i)))
    (hVolume : ∀ i,Tendsto (fun m=>oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))) atTop (𝓝 (ζ i)))
    {C : ℝ} (hC : 0≤C)
    (hBudget : ∀ i,∀ᶠ m in atTop,physicalHodgeBudget (hM i) (κ i) (σ i) (hV i m)≤C)
    (hZ : ∀ i,∀ᶠ m in atTop,Real.sqrt (σ i*(∫ q,exteriorEnergy (V i m) q ∂sphereVolume n))≤C)
    (hBulk : ∀ i,∀ᶠ m in atTop,Real.sqrt (σ i)*‖oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))‖≤C)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (σ i/κ i) (u i).value (u i).smooth.continuous) atTop (𝓝 0))
    (hW : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*‖sphereValueL2 n
      (spherePoissonJet (hM i) ((filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)).vec (hM i))).val‖) atTop (𝓝 0)) :
    let j i := filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
    let f i := filterF (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
    Tendsto (fun i=>κ i*⟪(centeredPhysicalTest (hM i) (j i)).val.snd,
      α i⟫_ℝ-
      ((n:ℝ)/2)*σ i*⟪sphereGradientVolume n
        (spherePoissonJet (hM i) ((κ i/σ i) • (f i).vec (hM i))),
        ζ i⟫_ℝ) atTop (𝓝 0) := by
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
  have h := physical_hodge_pair_fixed_surface_approx hn M hM κ σ hκ hσ k j f h₁ h₂ α ζ V hV hTrace hVolume hC hBudget hZ hBulk
    hK hJ hCross hW' hKJ hJF
  apply h.congr
  intro i
  rw [hFv]

end YauGap.Frequency
