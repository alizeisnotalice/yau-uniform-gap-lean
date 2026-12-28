module

public import YauGap.Hodge.PhysicalHodgeFinal

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent YauGap.Normal YauGap.Spectral

namespace YauGap.Hodge

variable {n : ℕ}

/-- Fixed-surface approximation version of the same Hodge conclusion.
All smooth representatives are on the actual given hypersurface, with
strong surface tangential and bulk L² convergence; the bounded exterior
energy is retained in the eventual physical budgets. The choice of a
diagonal index is performed only after each fixed-surface convergence. -/
theorem physical_hodge_pair_fixed_surface_approx (hn : 0<n)
    (M : ℕ→Set (LocalAmbient n)) (hM : ∀ i,Hypersurface (M i))
    (κ σ : ℕ→ℝ) (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (k j f : (i:ℕ)→testSpace (hM i))
    (h₁ : ∀ i,IsNormalPair (hM i) (embed (hM i) (k i)).val
      ((κ i/σ i) • (embed (hM i) (j i)).val))
    (h₂ : ∀ i,IsNormalPair (hM i) (embed (hM i) (j i)).val
      ((κ i/σ i) • (embed (hM i) (f i)).val))
    (α : (i:ℕ)→VectorL2 (M i)) (ζ : ℕ→Lp (LocalAmbient n) 2 (sphereVolume n))
    (V : ℕ→ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i m,ContDiff ℝ ∞ (V i m))
    (hTrace : ∀ i,Tendsto (fun m=>surfaceTangentFieldL2 (hM i) (V i m) (hV i m)) atTop (𝓝 (α i)))
    (hVolume : ∀ i,Tendsto (fun m=>oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))) atTop (𝓝 (ζ i)))
    {C : ℝ} (hC : 0≤C)
    (hBudget : ∀ i,∀ᶠ m in atTop,physicalHodgeBudget (hM i) (κ i) (σ i) (hV i m)≤C)
    (hZ : ∀ i,∀ᶠ m in atTop,Real.sqrt (σ i*(∫ q,exteriorEnergy (V i m) q ∂sphereVolume n))≤C)
    (hBulk : ∀ i,∀ᶠ m in atTop,Real.sqrt (σ i)*‖oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))‖≤C)
    (hK : Tendsto (fun i=>κ i*B (hM i) (k i) (k i)) atTop (𝓝 0))
    (hJ : Tendsto (fun i=>κ i*B (hM i) (j i) (j i)) atTop (𝓝 0))
    (hCross : Tendsto (fun i=>κ i*B (hM i) (k i) (j i)) atTop (𝓝 0))
    (hW : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*
      ‖sphereValueL2 n (spherePoissonJet (hM i) (embed (hM i) (j i)).val).val‖) atTop (𝓝 0))
    (hKJ : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (k i-j i)‖) atTop (𝓝 0))
    (hJF : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (j i-f i)‖) atTop (𝓝 0)) :
    Tendsto (fun i=>κ i*⟪(j i).val.snd,α i⟫_ℝ-
      ((n:ℝ)/2)*σ i*⟪sphereGradientVolume n
        (spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (f i)).val)),ζ i⟫_ℝ) atTop (𝓝 0) := by
  let G i := sphereGradientVolume n (spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (f i)).val))
  let R i m := κ i*⟪(j i).val.snd,surfaceTangentFieldL2 (hM i) (V i m) (hV i m)⟫_ℝ-
    ((n:ℝ)/2)*σ i*⟪G i,oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))⟫_ℝ
  let L i := κ i*⟪(j i).val.snd,α i⟫_ℝ-((n:ℝ)/2)*σ i*⟪G i,ζ i⟫_ℝ
  have hLim (i : ℕ) : Tendsto (R i) atTop (𝓝 (L i)) :=
    (((tendsto_const_nhds (x := (j i).val.snd)).inner (hTrace i)).const_mul (κ i)).sub
      ((((tendsto_const_nhds (x := G i)).inner (hVolume i))).const_mul ((n:ℝ)/2*σ i))
  have hApprox (i : ℕ) : ∃ m, |R i m-L i|<(1:ℝ)/(i+1) ∧
    physicalHodgeBudget (hM i) (κ i) (σ i) (hV i m)≤C ∧
    Real.sqrt (σ i*(∫ q,exteriorEnergy (V i m) q ∂sphereVolume n))≤C ∧
    Real.sqrt (σ i)*‖oneFormValueL2 n (oneFormJetL2 (V i m) (hV i m))‖≤C := by
    have he := Metric.tendsto_nhds.mp (hLim i) ((1:ℝ)/(i+1)) (by positivity)
    have he' : ∀ᶠ m in atTop, |R i m-L i|<(1:ℝ)/(i+1) := by
      simpa only [Real.dist_eq] using he
    exact (he'.and ((hBudget i).and ((hZ i).and (hBulk i)))).exists
  choose m hm using hApprox
  let V' i := V i (m i)
  let hV' i := hV i (m i)
  have hR := physical_hodge_pair_sequence_final hn M hM κ σ hκ hσ k j f h₁ h₂ V' hV' hC
    (fun i=>(hm i).2.1) (fun i=>(hm i).2.2.1) (fun i=>(hm i).2.2.2)
    hK hJ hCross hW hKJ hJF
  have hR' : Tendsto (fun i=>R i (m i)) atTop (𝓝 0) := hR
  have hε : Tendsto (fun i : ℕ => (1:ℝ)/(i+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hErr : Tendsto (fun i=>R i (m i)-L i) atTop (𝓝 0) := by
    have hb := squeeze_zero (fun i=>abs_nonneg (R i (m i)-L i)) (fun i=>(hm i).1.le) hε
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hb)
  have hL := hR'.sub hErr
  simpa only [sub_zero,sub_sub_cancel] using hL

end YauGap.Hodge
