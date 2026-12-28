module

public import YauGap.Limit.JointBall
public import YauGap.Limit.DistributionConcaveBlowup

/-! # Local contradiction directly from the rescaled rank-one jump tests -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

variable {n : ℕ}
local notation "Eucl[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

/-- The joint extraction preserves the positive mass and moving sampling
bounds along its subsequence, and every direction is tested on the same limit. -/
theorem no_local_blowup_of_rank_one_jump_tests {θ : ℝ} (hθ : 0 < θ)
    {U K₀ : Set Eucl[n]} (hU : IsOpen U) (hUD : U ⊆ jointInnerBall n θ)
    (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    (μi : ℕ → Measure Eucl[n]) (ν : ℕ → jointOuterBall n θ → sphere (0 : Eucl[n]) 1)
    (hν : ∀ i, Measurable (ν i)) (C : ℝ≥0)
    (hC : ∀ i, μi i (jointOuterBall n θ) ≤ (C : ℝ≥0∞))
    (hfin : ∀ i, μi i (jointOuterBall n θ) ≠ ⊤ := fun i => ne_top_of_le_ne_top (by simp) (hC i))
    (m : ℝ≥0∞) (hm : 0 < m) (hmass : ∀ᶠ i in atTop, m ≤ μi i K₀)
    {Vn wn : ℕ → Eucl[n] → ℝ} {V w : Eucl[n] → ℝ}
    (hVn : ∀ i, ContinuousOn (Vn i) (jointOuterBall n θ))
    (hV : ContinuousOn V (jointOuterBall n θ)) (hVm : Measurable V)
    (hposn : ∀ i, ∀ x ∈ jointOuterBall n θ, 0 ≤ Vn i x)
    (hpos : ∀ x ∈ jointOuterBall n θ, 0 ≤ V x) (hVlow : ∀ x ∈ U, 1 / 2 ≤ V x)
    (hVuni : TendstoUniformlyOn Vn V atTop (jointOuterBall n θ))
    (hwn : ∀ i, ContinuousOn (wn i) (jointOuterBall n θ))
    (hw : ContinuousOn w (jointOuterBall n θ)) (hwm : Measurable w)
    (hwuni : TendstoUniformlyOn wn w atTop (jointOuterBall n θ))
    (r ε : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hε : ∀ k, 0 < ε k)
    (hr0 : Tendsto r atTop (𝓝 0)) (hε0 : Tendsto ε atTop (𝓝 0))
    (A : ℕ → ℕ → Set Eucl[n])
    (hbad : ∀ k, ∀ᶠ i in atTop,
      Exc U (jointInnerBall n θ) (wn i) (r k) (ε k * r k) ≤ᵐ[μi i] A i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C₀ : ℝ≥0∞) (hC₀fin : C₀ ≠ ⊤)
    (hC₀ : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C₀)
    (hres : ∀ (v : Eucl[n]) (φ : Eucl[n] → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ jointInnerBall n θ → (∀ x, 0 ≤ φ x) →
      Tendsto (fun i => (∫ x, wn i x * iteratedFDeriv ℝ 2 φ x ![v, v]) +
        (∫ z : jointOuterBall n θ, (φ z.val * ⟪v, (ν i z).val⟫ ^ 2) * Vn i z.val
          ∂(compactAreaMeasure (μi i) (hfin i) : Measure (jointOuterBall n θ)))) atTop (𝓝 0)) :
    False := by
  obtain ⟨τ, s, hs, hweak, htrace, _, hH⟩ :=
    exists_joint_blowup_hessian_limit hθ μi ν hν C hC hfin hVn hV hVm hposn hpos hVuni
      hwn hw hwuni hres
  let μarea := jointArea (τ : Measure (PositionNormal (jointOuterBall n θ)))
  let : IsFiniteMeasure μarea :=
    (τ : Measure (PositionNormal (jointOuterBall n θ))).isFiniteMeasure_map jointPosition
  let : Measure.Regular μarea := inferInstance
  have hDK : jointInnerBall n θ ⊆ jointOuterBall n θ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hwu : TendstoUniformlyOn (wn ∘ s) w atTop (jointInnerBall n θ) :=
    fun U₀ hU₀ => hs.tendsto_atTop.eventually ((hwuni.mono hDK) U₀ hU₀)
  exact no_local_euclidean_blowup_of_distributional_hessian hU isOpen_ball (convex_ball _ _) hUD
    hK₀ hK₀U μarea (μi ∘ s) hweak m hm (hs.tendsto_atTop.eventually hmass)
    w (hw.mono hDK) hwm (wn ∘ s) hwu r ε hr hε hr0 hε0 (A ∘ s)
    (fun k => hs.tendsto_atTop.eventually (hbad k)) (N ∘ s) (hN.comp hs.tendsto_atTop)
    C₀ hC₀fin (hs.tendsto_atTop.eventually hC₀) V hVm (hV.mono hDK) hVlow
    (jointDirection (τ : Measure (PositionNormal (jointOuterBall n θ))) V) hH
    (congrArg (fun μ : Measure Eucl[n] => μ.restrict (jointInnerBall n θ)) htrace)

end YauGap.Limit
