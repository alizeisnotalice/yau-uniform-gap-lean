module

public import YauGap.Hodge.PhysicalHodgeBound

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent YauGap.Normal YauGap.Spectral

namespace YauGap.Hodge

variable {n : ℕ}

/-- The genuine smooth physical sequence version of the Hodge test.
The only vanishing bulk input is the true normalized centered scalar
norm, supplied by the separate spectral-chain argument. -/
theorem physical_hodge_pair_sequence_limit (hn : 0<n)
    (M : ℕ→Set (LocalAmbient n)) (hM : ∀ i,Hypersurface (M i))
    (κ σ : ℕ→ℝ) (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    (k j : (i:ℕ)→testSpace (hM i))
    (hPair : ∀ i,IsNormalPair (hM i) (embed (hM i) (k i)).val
      ((κ i/σ i) • (embed (hM i) (j i)).val))
    (V : ℕ→LocalAmbient n→LocalAmbient n) (hV : ∀ i,ContDiff ℝ ∞ (V i))
    {C : ℝ} (hC : 0≤C)
    (hBudget : ∀ i,physicalHodgeBudget (hM i) (κ i) (σ i) (hV i)≤C)
    (hZ : ∀ i,Real.sqrt (σ i*(∫ q,exteriorEnergy (V i) q ∂sphereVolume n))≤C)
    (hK : Tendsto (fun i=>κ i*B (hM i) (k i) (k i)) atTop (𝓝 0))
    (hJ : Tendsto (fun i=>κ i*B (hM i) (j i) (j i)) atTop (𝓝 0))
    (hCross : Tendsto (fun i=>κ i*B (hM i) (k i) (j i)) atTop (𝓝 0))
    (hW : Tendsto (fun i=>(κ i/Real.sqrt (σ i))*
      ‖sphereValueL2 n (spherePoissonJet (hM i) (embed (hM i) (j i)).val).val‖) atTop (𝓝 0)) :
    Tendsto (fun i=>κ i*⟪(j i).val.snd,surfaceTangentFieldL2 (hM i) (V i) (hV i)⟫_ℝ-
      ((n:ℝ)/2)*κ i*⟪sphereGradientVolume n (spherePoissonJet (hM i) (embed (hM i) (j i)).val),
        oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ) atTop (𝓝 0) := by
  let A i := κ i*B (hM i) (j i) (j i)
  let D i := κ i*B (hM i) (k i) (k i)
  let E i := κ i*B (hM i) (k i) (j i)
  let W i := (κ i/Real.sqrt (σ i))*‖sphereValueL2 n (spherePoissonJet (hM i) (embed (hM i) (j i)).val).val‖
  have hA₀ (i : ℕ) : 0≤A i := mul_nonneg (hκ i).le (B_nonneg (hM i) hn _)
  have hD₀ (i : ℕ) : 0≤D i := mul_nonneg (hκ i).le (B_nonneg (hM i) hn _)
  have hE₀ (i : ℕ) : 0≤E i := by
    let s := σ i/κ i
    have hs : 0<s := div_pos (hσ i) (hκ i)
    have hPair' : IsNormalPair (hM i) (embed (hM i) (k i)).val (s⁻¹ • (embed (hM i) (j i)).val) := by
      rw [show s⁻¹=κ i/σ i by dsimp [s]; field_simp]
      exact hPair i
    let Q := inClosure (hM i) (k i)+inClosure (hM i) (j i)
    have hS := adjacent_normal_graph_split (hM i) hn hs (k i) (j i) hPair'
    have hh := (graphFullR_centered_cross (hM i) hn hs Q).2.2
    rw [hS.1,hS.2] at hh
    exact mul_nonneg (hκ i).le hh
  let R i := Real.sqrt (A i*C)+Real.sqrt (D i*C)+2*Real.sqrt (E i*C)+
    (Real.sqrt (2*E i)+(n:ℝ)*Real.sqrt (n+2)*W i)*C
  let err i := κ i*⟪(j i).val.snd,surfaceTangentFieldL2 (hM i) (V i) (hV i)⟫_ℝ-
      ((n:ℝ)/2)*κ i*⟪sphereGradientVolume n (spherePoissonJet (hM i) (embed (hM i) (j i)).val),
        oneFormValueL2 n (oneFormJetL2 (V i) (hV i))⟫_ℝ
  have hb (i : ℕ) : |err i|≤R i := by
    have h := physical_hodge_pair_error_bound (hM i) hn (hκ i) (hσ i) (k i) (j i) (hPair i) (hV i)
    refine h.trans ?_
    rw [show 2*κ i*B (hM i) (k i) (j i)=2*E i by dsimp [E]; ring]
    change Real.sqrt (A i*physicalHodgeBudget (hM i) (κ i) (σ i) (hV i))+
      Real.sqrt (D i*physicalHodgeBudget (hM i) (κ i) (σ i) (hV i))+
      2*Real.sqrt (E i*physicalHodgeBudget (hM i) (κ i) (σ i) (hV i))+
      (Real.sqrt (2*E i)+(n:ℝ)*Real.sqrt (n+2)*W i)*
        Real.sqrt (σ i*(∫ q,exteriorEnergy (V i) q ∂sphereVolume n))≤R i
    dsimp only [R]
    have hW₀ : 0≤W i := mul_nonneg (div_nonneg (hκ i).le (Real.sqrt_nonneg _)) (norm_nonneg _)
    gcongr <;> first | exact hA₀ i | exact hD₀ i | exact hE₀ i | exact hBudget i | exact hZ i
  have hR : Tendsto R atTop (𝓝 0) := by
    have hA : Tendsto (fun i=>Real.sqrt (A i*C)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul,Real.sqrt_zero,Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hJ.mul_const C))
    have hD : Tendsto (fun i=>Real.sqrt (D i*C)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul,Real.sqrt_zero,Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hK.mul_const C))
    have hE : Tendsto (fun i=>Real.sqrt (E i*C)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul,Real.sqrt_zero,Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hCross.mul_const C))
    have hE' : Tendsto (fun i=>Real.sqrt (2*E i)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul,Real.sqrt_zero,Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hCross.const_mul 2))
    have hW' := hW.const_mul ((n:ℝ)*Real.sqrt (n+2))
    simpa only [R,zero_add,add_zero,mul_zero,zero_mul] using
      ((hA.add hD).add (hE.const_mul 2)).add ((hE'.add hW').mul_const C)
  have hl := squeeze_zero (fun i => abs_nonneg (err i)) hb hR
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hl)

end YauGap.Hodge
