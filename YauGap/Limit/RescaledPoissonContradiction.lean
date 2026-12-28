module

public import YauGap.Limit.RescaledPoissonLimits
public import YauGap.Limit.RescaledFunctionCompactness

@[expose] public noncomputable section

open scoped BigOperators ContDiff ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

/-- The local blow-up contradiction applied to actual rotated sphere Poisson charts.
The hypotheses are the physical regular energy estimate, compact-window value and
Lipschitz bounds, and the mass and sampling bounds from the selected centers. The
weak Hessian tests and the common subsequence of potentials are constructed. -/
theorem no_local_blowup_of_rotated_sphericalPoisson {n : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hn : 1 ≤ n)
    (D : ℕ → SphericalPoissonChartData n (jointOuterBall n θ))
    (e : sphere (0 : E (n + 1)) 1)
    {X : E (n + 1) → E (n + 2)} (hX : ContDiff ℝ 2 X) (hGram : Area.chartGram X 0 = 1)
    (hXreg : ∀ x, Injective (fderiv ℝ X x)) (hXSphere : ∀ x, ‖X x‖ = 1)
    (hX₀ : ∀ v, ‖fderiv ℝ X 0 v‖ = ‖v‖)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0))
    {W : Set (E (n + 1))} (hW : IsOpen W) (hKW : jointOuterBall n θ ⊆ W)
    {L : ℝ≥0} (hLipw : ∀ i, LipschitzOnWith L (D i).value W)
    (hLipV : ∀ i, LipschitzOnWith L (D i).V W) {R : ℝ}
    (hRw : ∀ i x, x ∈ jointOuterBall n θ → ‖(D i).value x‖ ≤ R)
    (hRV : ∀ i x, x ∈ jointOuterBall n θ → ‖(D i).V x‖ ≤ R)
    (hVlow : ∀ i x, x ∈ jointOuterBall n θ → 1 / 2 ≤ (D i).V x)
    (hRad : ∀ i s q, q ∈ closure (region (D i).interface (D i).sides s) →
      ∀ᶠ (y : E (n + 2)) in 𝓝 q, fderiv ℝ ((D i).chambers s) y y = 0)
    (hEnergy : Tendsto (fun i => (D i).radius ^ ((3 : ℤ) - n) *
      ∫ q in (D i).chart.point '' jointOuterBall n θ, glueSphereRegions (D i).interface (D i).sides
        (sphereHessianSquared ∘ (D i).chambers) q ∂sphereVolume n) atTop (𝓝 0))
    {U K₀ : Set (E (n + 1))} (hU : IsOpen U) (hUD : U ⊆ jointInnerBall n θ)
    (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    (C : ℝ≥0) (hC : ∀ i, (D i).measure (jointOuterBall n θ) ≤ (C : ℝ≥0∞))
    (m : ℝ≥0∞) (hm : 0 < m) (hmass : ∀ᶠ i in atTop, m ≤ (D i).measure K₀)
    (r ε : ℕ → ℝ) (hr₁ : ∀ k, 0 < r k) (hε : ∀ k, 0 < ε k)
    (hr₀ : Tendsto r atTop (𝓝 0)) (hε₀ : Tendsto ε atTop (𝓝 0))
    (A : ℕ → ℕ → Set (E (n + 1)))
    (hbad : ∀ k, ∀ᶠ i in atTop,
      Exc U (jointInnerBall n θ) (D i).value (r k) (ε k * r k) ≤ᵐ[(D i).measure] A i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C₀ : ℝ≥0∞) (hC₀fin : C₀ ≠ ⊤)
    (hC₀ : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), (D i).measure (A i k)) ≤ C₀) : False := by
  let K := jointOuterBall n θ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hUK : U ⊆ K :=
    hUD.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨w, V, s, hs, hwm, hVm, hwCont, hVCont, hwUni, hVUni⟩ :=
    exists_uniformOn_subseq_pair_lipschitz hK (fun i => (D i).value) (fun i => (D i).V)
      (fun i => (hLipw i).mono hKW) (fun i => (hLipV i).mono hKW) hRw hRV
  let d := D ∘ s
  have hs' := hs.tendsto_atTop
  have hVmin : ∀ x ∈ K, 1 / 2 ≤ V x :=
    le_limit_on_of_tendstoUniformlyOn hVUni (Eventually.of_forall fun i => hVlow (s i))
  have T := covariantBlowupTests_of_rotated_sphericalPoisson hθ d hn e hX hGram hXreg hXSphere hX₀
    (B ∘ s) (fun i => hPoint (s i)) (hr.comp hs') hW hKW
    (Eventually.of_forall fun i => hLipw (s i)) (fun i => hRad (s i)) (hEnergy.comp hs')
  exact no_local_blowup_of_covariant_chart_tests hθ hU hUD hK₀ hK₀U (fun i => (d i).measure)
    C (fun i => hC (s i)) (fun i => (d i).measure_ne_top hK.measurableSet) m hm (hs'.eventually hmass)
    (fun i => ((hLipV (s i)).mono hKW).continuousOn) hVCont.continuousOn hVm
    (fun i x hx => (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (hVlow (s i) x hx))
    (fun x hx => (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (hVmin x hx))
    (fun x hx => hVmin x (hUK hx)) hVUni
    (fun i => ((hLipw (s i)).mono hKW).continuousOn) hwCont.continuousOn hwm hwUni
    r ε hr₁ hε hr₀ hε₀ (fun i k => A (s i) k) (fun k => hs'.eventually (hbad k))
    (N ∘ s) (hN.comp hs') C₀ hC₀fin (hs'.eventually hC₀) T

end YauGap.Limit
