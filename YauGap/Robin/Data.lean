module

public import YauGap.Normal.Operator
public import YauGap.Extension.EquatorWeak

/-! # The Robin condition as a transmission problem on the full round sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Robin

open YauGap.Normal Resolvent Harmonic Limit Geometry Extension

variable {n : ℕ} {M : Set (E (n+2))} {s : ℝ} {b : E (n+2) → ℝ}
    {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}

structure Data (hM : Hypersurface M) (s : ℝ) (b : E (n+2) → ℝ)
    (u : ScalarL2 M) where
  seq : ℕ → E (n+2) → ℝ
  smooth : ∀ k, ContDiff ℝ ∞ (seq k)
  p : SideJetSpace (unitSphere n)
  jetLimit : Tendsto (fun k => sideJetL2 (unitSphere n) (seq k) (smooth k)) atTop (𝓝 p)
  traceLimit : Tendsto (fun k => surfaceL2 hM (seq k) (smooth k).continuous) atTop (𝓝 u)
  test : ∀ g : E (n+2) → ℝ, ∀ hg : ContDiff ℝ ∞ g,
    s * ⟪sideGradientL2 (unitSphere n) p,
      sideGradientL2 (unitSphere n) (sideJetL2 (unitSphere n) g hg)⟫_ℝ +
      ⟪u,surfaceL2 hM g hg.continuous⟫_ℝ = surfaceInner M b g

theorem approximating (hM : Hypersurface M) (p : sphereMeanZeroSpace n) :
    ∃ f : ℕ → E (n+2) → ℝ, ∃ hf : ∀ j, ContDiff ℝ ∞ (f j),
      Tendsto (fun k => sideJetL2 (unitSphere n) (f k) (hf k)) atTop (𝓝 p.val) ∧
      Tendsto (fun k => surfaceL2 hM (f k) (hf k).continuous) atTop (𝓝 (sphereJetTrace hM p)) := by
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_centeredSphereJetIn n p)
  choose f hf using hq
  refine ⟨fun k => (f k).val.val, fun k => SmoothSphereTests.smooth (f k).val, ?_, ?_⟩
  · exact (continuous_subtypeVal.continuousAt.tendsto.comp ht).congr fun k =>
      congrArg Subtype.val (hf k).symm
  · exact ((sphereJetTrace hM).continuous.continuousAt.tendsto.comp ht).congr fun k => by
      rw [comp_apply, ← hf k, sphereJetTrace_centered hM (trace_bound hM)]
      rfl

theorem poisson_test (hM : Hypersurface M) (q : centered hM)
    (g : E (n+2) → ℝ) (hg : ContDiff ℝ ∞ g) :
    ⟪bulkGradient hM q,sideGradientL2 (unitSphere n)
        (sideJetL2 (unitSphere n) g hg)⟫_ℝ = ⟪q.val,surfaceL2 hM g hg.continuous⟫_ℝ := by
  have he := spherePoissonJet_weak hM (trace_bound hM) q.val g hg
  rw [spherePoissonCompensation, centered_mean, zero_div, zero_mul, sub_zero,
    ← sideMeasure_unitSphere] at he
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [sideGradientL2_sideJetL2_ae (D := unitSphere n) g hg] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [surfaceL2_ae hM g hg.continuous] with x hx
    rw [hx, Real.inner_apply, mul_comm]

theorem data_of_robin (hM : Hypersurface M) (q : centered hM) (hb : ContDiff ℝ ∞ b)
    (he : sphereJetTrace hM (spherePoissonJet hM q.val) + s • q.val =
      surfaceL2 hM b hb.continuous) :
    Nonempty (Data hM s b (sphereJetTrace hM (spherePoissonJet hM q.val))) := by
  obtain ⟨f,hf,hp,hu⟩ := approximating hM (spherePoissonJet hM q.val)
  refine ⟨f,hf,_,hp,hu,?_⟩
  intro g hg
  rw [← inner_surfaceL2 hM hb.continuous hg.continuous, ← he, inner_add_left,
    real_inner_smul_left, add_comm]
  rw [← poisson_test hM q g hg]

variable {hM : Hypersurface M} {u : ScalarL2 M}

theorem Data.equator_test (w : Data hM s b u) (hi : i '' unitSphere n = equator (n+1))
    {G : E ((n+1)+2) → ℝ} (hG : ContDiff ℝ ∞ G) :
    Tendsto (fun k => s * dirichletForm (equator (n+1)) (roundLift i (w.seq k)) G +
      surfaceInner M (w.seq k) (G ∘ i)) atTop (𝓝 (surfaceInner M b (G ∘ i))) := by
  have hg : ContDiff ℝ ∞ (G ∘ i) := hG.comp i.toContinuousLinearMap.contDiff
  let D := unitSphere n
  have hq := ((sideGradientL2 D).continuous.continuousAt.tendsto.comp w.jetLimit).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := sideGradientL2 D (sideJetL2 D (G ∘ i) hg)))
  have ht := w.traceLimit.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := surfaceL2 hM (G ∘ i) hg.continuous))
  rw [← w.test (G ∘ i) hg]
  refine ((hq.const_mul s).add ht).congr fun k => ?_
  rw [supported_pair hi (isCompact_unitSphere n).measurableSet (w.smooth k) hG
    (fun _ hx => hx.2), ← inner_surfaceL2 hM (w.smooth k).continuous hg.continuous]
  rfl

end YauGap.Robin
