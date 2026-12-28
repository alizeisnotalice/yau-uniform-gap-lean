module

public import YauGap.Sampling.LocalAbsorption

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

/-- The genuinely sphere-continuous representative in Lemma 4.3
need not satisfy any ambient measurability condition away from the
sphere. The cap is absorbed into 'sufficiently small' exactly. -/
theorem localAbsorption_sphere_representative (n : ℕ) (hn : 2≤n) {γ₀ δ d₀ : ℝ}
    (hγ₀ : 0<γ₀) (hδ : 0<δ) (hd₀ : 0<d₀) (hd₁ : d₀≤1) :
    ∃ M₀ ε₀ : ℝ,0<M₀ ∧ 0<ε₀ ∧
      ∀ {M : Set (E (n+2))} (hM : Hypersurface M) (c : ℝ≥0∞) (hc : c≠⊤)
      {σ : ℝ} (hσ : 0<σ) (x : sphere (0 : E (n+2)) 1),
      let d:=densityRadius (volumeSphereTraceMeasure M c) n σ d₀ x
      d≤ε₀ →
      ∀ (Z : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n)),
      (∀ y∈unitSphere n,0≤Z y ∧ Z y≤1) →
      localAbsorptionDistribution (c•surfaceMeasure M) (γ₀/σ) (ball x.val (M₀*d)) Z →
      Z x.val<δ := by
  obtain ⟨M₀,ε,hM₀,hε,h⟩:=localAbsorption_continuous n hn hγ₀ hδ
  refine ⟨M₀,min ε (d₀/2),hM₀,lt_min hε (by positivity),?_⟩
  intro M hM c hc σ hσ x d hd Z hZ hBounds hEq
  have hBelow : d<d₀ := (hd.trans (min_le_right _ _)).trans_lt (by linarith)
  classical
  let W:=(unitSphere n).piecewise Z (fun _=>0)
  have hWm : Measurable W:= hZ.measurable_piecewise continuousOn_const (isCompact_unitSphere n).measurableSet
  have hWS : EqOn W Z (unitSphere n) := fun y hy=>by simp [W,hy]
  have hW : ContinuousOn W (unitSphere n) := hZ.congr hWS
  have hWB (y : E (n+2)) (hy : y∈unitSphere n) : 0≤W y∧W y≤1 := by
    rw [hWS hy]
    exact hBounds y hy
  have hμ : ∀ᵐ y ∂(c•surfaceMeasure M),y∈unitSphere n :=
    Measure.ae_smul_measure ((ae_restrict_mem hM.1.measurableSet).mono
      (fun y hy=>hM.2.2.1 y hy)) c
  have hWE := localAbsorptionDistribution_congr (c•surfaceMeasure M) hμ hEq Subset.rfl
    (fun y hy=>hWS hy.2)
  have hResult := h hM c hc hσ hd₀ hd₁ x hBelow (hd.trans (min_le_left _ _)) W hWm hW hWB hWE
  have hx : x.val∈unitSphere n := by change ‖x.val‖=1;simpa only [mem_sphere,dist_zero_right] using x.property
  simpa only [hWS hx] using hResult

end YauGap.Sampling
