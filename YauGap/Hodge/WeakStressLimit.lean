module

public import YauGap.Hodge.WeakStressBound

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation YauGap.Resolvent

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

/-- Genuine weak continuity of a gradient-charge estimate along the smooth
Hodge approximants, which have simultaneous actual H¹ and trace-L² limits. -/
theorem gradientCharge_bound_traceLimit (hM : Hypersurface M)
    {b : LocalAmbient n → ℝ} (hb : ContDiff ℝ ∞ b)
    {K : ℝ} (hBound : ∀ (V : LocalAmbient n → LocalAmbient n) (hV : ContDiff ℝ ∞ V),
      |⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
        surfaceTangentFieldL2 hM V hV⟫_ℝ| ≤ K*‖oneFormJetL2 V hV‖)
    (V : ℕ → LocalAmbient n → LocalAmbient n) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {z : OneFormJetL2 n} {η : VectorL2 M}
    (hz : Tendsto (fun i => oneFormJetL2 (V i) (hV i)) atTop (𝓝 z))
    (hη : Tendsto (fun i => surfaceTangentFieldL2 hM (V i) (hV i)) atTop (𝓝 η)) :
    |⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),η⟫_ℝ| ≤ K*‖z‖ := by
  let G := surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
  have he : Tendsto (fun i => |⟪G,surfaceTangentFieldL2 hM (V i) (hV i)⟫_ℝ|) atTop (𝓝 |⟪G,η⟫_ℝ|) :=
    ((tendsto_const_nhds (x := G)).inner hη).abs
  exact le_of_tendsto_of_tendsto he (hz.norm.const_mul K) (Eventually.of_forall fun i => hBound (V i) (hV i))

/-- The actual coexact trace resulting from the Hodge decomposition satisfies
the stress estimate even though its limiting field need only belong to H¹. -/
theorem weak_gradientCharge_coexact_trace_bound (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y=0)
    (hL : ∀ s q, q ∈ region M c s → Laplacian.laplacian (f s) q=0)
    {a b : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hTrace : ∀ s, EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    (V : ℕ → LocalAmbient n → LocalAmbient n) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {z : OneFormJetL2 n} {η : VectorL2 M}
    (hz : Tendsto (fun i => oneFormJetL2 (V i) (hV i)) atTop (𝓝 z))
    (hη : Tendsto (fun i => surfaceTangentFieldL2 hM (V i) (hV i)) atTop (𝓝 η)) :
    |⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),η⟫_ℝ| ≤
      (Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1])+
        (n:ℝ)*Real.sqrt (n+2)*Real.sqrt (∫ q in sphere 0 1 \ M, (glueSphereRegions M c f q)^2 ∂μHE[n+1]))*
      ‖z‖ :=
  gradientCharge_bound_traceLimit hM hb (fun _ hU => weak_gradientCharge_H1_bound hM hc hf hE hL ha hb
    hTrace hCharge hU) V hV hz hη

theorem weak_gradientCharge_coexact_trace_energy_bound (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y=0)
    (hL : ∀ s q, q ∈ region M c s → Laplacian.laplacian (f s) q=0)
    {a b : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hTrace : ∀ s, EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    (V : ℕ → LocalAmbient n → LocalAmbient n) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {z : OneFormJetL2 n} {η : VectorL2 M}
    (hz : Tendsto (fun i => oneFormJetL2 (V i) (hV i)) atTop (𝓝 z))
    (hη : Tendsto (fun i => surfaceTangentFieldL2 hM (V i) (hV i)) atTop (𝓝 η)) :
    |⟪surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),η⟫_ℝ| ≤
      (Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1])+
        (n:ℝ)*Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c
          (fun s q => ‖radialTangentField (gradient (f s)) q‖^2) q ∂μHE[n+1]))*
      ‖z‖ :=
  gradientCharge_bound_traceLimit hM hb (fun _ hU => weak_gradientCharge_H1_energy_bound hM hc hf hE hL ha hb
    hTrace hCharge hU) V hV hz hη

end

end YauGap.Hodge
