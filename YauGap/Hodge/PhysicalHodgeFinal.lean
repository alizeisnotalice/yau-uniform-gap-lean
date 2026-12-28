module

public import YauGap.Hodge.PhysicalHodgeSequence

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent YauGap.Normal YauGap.Spectral

namespace YauGap.Hodge

variable {n : ℕ}

/-- The physical adjacent harmonic gradient difference paired with the
actual bulk one-form tends to zero, using only the two true scaled
surface L² mismatches and the bounded physical bulk test norm. -/
theorem physical_bulk_difference_pair_tendsto_zero (M : ℕ→Set (LocalAmbient n))
    (hM : ∀ i,Hypersurface (M i)) (κ σ : ℕ→ℝ) (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (k j f : (i:ℕ)→testSpace (hM i))
    (h₁ : ∀ i,IsNormalPair (hM i) (embed (hM i) (k i)).val
      ((κ i/σ i) • (embed (hM i) (j i)).val))
    (h₂ : ∀ i,IsNormalPair (hM i) (embed (hM i) (j i)).val
      ((κ i/σ i) • (embed (hM i) (f i)).val))
    (V : ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i,ContDiff ℝ ∞ (V i))
    {C : ℝ} (hC : 0≤C)
    (hBulk : ∀ i,Real.sqrt (σ i)*‖oneFormValueL2 n (oneFormJetL2 (V i) (hV i))‖≤C)
    (hKJ : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (k i-j i)‖) atTop (𝓝 0))
    (hJF : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (j i-f i)‖) atTop (𝓝 0)) :
    Tendsto (fun i=>σ i*⟪sphereGradientVolume n
      (spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (j i)).val)-
       spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (f i)).val)),
      oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ) atTop (𝓝 0) := by
  let P i := spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (j i)).val)-
        spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (f i)).val)
  let ζ i := oneFormValueL2 n (oneFormJetL2 (V i) (hV i))
  let A i := Real.sqrt (κ i)*‖embed (hM i) (k i-j i)‖
  let B i := Real.sqrt (κ i)*‖embed (hM i) (j i-f i)‖
  let R i := C*Real.sqrt (A i*B i)
  have hb (i : ℕ) : |σ i*⟪sphereGradientVolume n (P i),ζ i⟫_ℝ|≤R i := by
    have h := adjacent_normal_bulk_difference_scaled (hM i) (hκ i) (hσ i)
      (k i) (j i) (f i) (h₁ i) (h₂ i)
    have hP : Real.sqrt (σ i)*‖sphereGradientVolume n (P i)‖≤Real.sqrt (A i*B i) := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt (hσ i).le,Real.sq_sqrt (by dsimp [A,B]; positivity)]
      dsimp [A,B]
      change σ i*‖sphereGradientVolume n (P i)‖^2≤_
      change σ i*‖sphereGradientVolume n (P i)‖^2≤κ i*‖embed (hM i) (k i-j i)‖*‖embed (hM i) (j i-f i)‖ at h
      refine h.trans_eq ?_
      calc
        _ = (Real.sqrt (κ i))^2*‖embed (hM i) (k i-j i)‖*‖embed (hM i) (j i-f i)‖ := by rw [Real.sq_sqrt (hκ i).le]
        _ = _ := by
          change (Real.sqrt (κ i))^2*‖embed (hM i) (k i-j i)‖*‖embed (hM i) (j i-f i)‖ =
            (Real.sqrt (κ i)*‖embed (hM i) (k i-j i)‖)*(Real.sqrt (κ i)*‖embed (hM i) (j i-f i)‖)
          ring
    rw [abs_mul,abs_of_pos (hσ i)]
    have hi := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (sphereGradientVolume n (P i)) (ζ i)) (hσ i).le
    refine hi.trans ?_
    have he : σ i*(‖sphereGradientVolume n (P i)‖*‖ζ i‖)=
      (Real.sqrt (σ i)*‖ζ i‖)*(Real.sqrt (σ i)*‖sphereGradientVolume n (P i)‖) := by
      have hs := Real.sq_sqrt (hσ i).le
      nlinarith only [congrArg (fun w : ℝ=>w*‖sphereGradientVolume n (P i)‖*‖ζ i‖) hs]
    rw [he]
    exact mul_le_mul (hBulk i) hP (by positivity) hC
  have hRt : Tendsto R atTop (𝓝 0) := by
    have h := hKJ.mul hJF
    have hs : Tendsto (fun i=>Real.sqrt (A i*B i)) atTop (𝓝 0) := by
      simpa only [zero_mul,Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp h)
    simpa only [R,mul_zero] using hs.const_mul C
  have hlim := squeeze_zero (fun i=>abs_nonneg (σ i*⟪sphereGradientVolume n (P i),ζ i⟫_ℝ)) hb hRt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hlim)

/-- Actual smooth-form sequence Hodge test with the second true harmonic
potential, as in Lemma 3.1. The spectral-chain centered-value limit is
stated explicitly as the required upstream hypothesis. -/
theorem physical_hodge_pair_sequence_final (hn : 0<n)
    (M : ℕ→Set (LocalAmbient n)) (hM : ∀ i,Hypersurface (M i))
    (κ σ : ℕ→ℝ) (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (k j f : (i:ℕ)→testSpace (hM i))
    (h₁ : ∀ i,IsNormalPair (hM i) (embed (hM i) (k i)).val
      ((κ i/σ i) • (embed (hM i) (j i)).val))
    (h₂ : ∀ i,IsNormalPair (hM i) (embed (hM i) (j i)).val
      ((κ i/σ i) • (embed (hM i) (f i)).val))
    (V : ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i,ContDiff ℝ ∞ (V i))
    {C : ℝ} (hC : 0≤C)
    (hBudget : ∀ i,physicalHodgeBudget (hM i) (κ i) (σ i) (hV i)≤C)
    (hZ : ∀ i,Real.sqrt (σ i*(∫ q,exteriorEnergy (V i) q ∂sphereVolume n))≤C)
    (hBulk : ∀ i,Real.sqrt (σ i)*‖oneFormValueL2 n (oneFormJetL2 (V i) (hV i))‖≤C)
    (hK : Tendsto (fun i=>κ i*B (hM i) (k i) (k i)) atTop (𝓝 0))
    (hJ : Tendsto (fun i=>κ i*B (hM i) (j i) (j i)) atTop (𝓝 0))
    (hCross : Tendsto (fun i=>κ i*B (hM i) (k i) (j i)) atTop (𝓝 0))
    (hW : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*
      ‖sphereValueL2 n (spherePoissonJet (hM i) (embed (hM i) (j i)).val).val‖) atTop (𝓝 0))
    (hKJ : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (k i-j i)‖) atTop (𝓝 0))
    (hJF : Tendsto (fun i=>Real.sqrt (κ i)*‖embed (hM i) (j i-f i)‖) atTop (𝓝 0)) :
    Tendsto (fun i=>κ i*⟪(j i).val.snd,surfaceTangentFieldL2 (hM i) (V i) (hV i)⟫_ℝ-
      ((n:ℝ)/2)*σ i*⟪sphereGradientVolume n
        (spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (f i)).val)),
        oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ) atTop (𝓝 0) := by
  have h := physical_hodge_pair_sequence_limit hn M hM κ σ hκ hσ k j h₁ V hV hC hBudget hZ hK hJ hCross hW
  have hD := (physical_bulk_difference_pair_tendsto_zero M hM κ σ hκ hσ k j f h₁ h₂ V hV hC hBulk hKJ hJF).const_mul ((n:ℝ)/2)
  have ht := h.add hD
  simp only [mul_zero,add_zero] at ht
  refine ht.congr ?_
  intro i
  change κ i*⟪(j i).val.snd,surfaceTangentFieldL2 (hM i) (V i) (hV i)⟫_ℝ-
      ((n:ℝ)/2)*κ i*⟪sphereGradientVolume n (spherePoissonJet (hM i) (embed (hM i) (j i)).val),
        oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ+
      ((n:ℝ)/2)*(σ i*⟪sphereGradientVolume n
        (spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (j i)).val)-
         spherePoissonJet (hM i) ((κ i/σ i) • (embed (hM i) (f i)).val)),
        oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ)=_
  rw [map_sub,inner_sub_left,map_smul,map_smul,real_inner_smul_left]
  have he : σ i*(κ i/σ i)=κ i := by field_simp [(hσ i).ne']
  have hh := congrArg (fun b:ℝ=>((n:ℝ)/2)*b*⟪sphereGradientVolume n
    (spherePoissonJet (hM i) (embed (hM i) (j i)).val),oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ) he
  nlinarith only [hh]

end YauGap.Hodge
