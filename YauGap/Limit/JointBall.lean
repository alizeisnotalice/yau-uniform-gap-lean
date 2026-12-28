module

public import YauGap.Limit.JointLimit
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The joint jump limit on the blow-up balls of Section 6.5 -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

variable {n : ℕ}
local notation "Eucl[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

/-- The closed ball used for the joint compactness argument. -/
def jointOuterBall (n : ℕ) (θ : ℝ) : Set Eucl[n] := closedBall 0 (11 * θ)

/-- Compactly supported distributional tests are taken strictly inside the
closed ball used to extract the joint measures. -/
def jointInnerBall (n : ℕ) (θ : ℝ) : Set Eucl[n] := ball 0 (8 * θ)

/-- One subsequence realizes the Euclidean area limit, the positive
directional jump measures, and their exact trace. The residual hypothesis
is tested against the actual rank-one density on each area measure. In
particular the area on the boundary of the closed ball need not vanish. -/
theorem exists_joint_blowup_hessian_limit {θ : ℝ} (hθ : 0 < θ)
    (μi : ℕ → Measure Eucl[n]) (ν : ℕ → jointOuterBall n θ → sphere (0 : Eucl[n]) 1)
    (hν : ∀ i, Measurable (ν i)) (C : ℝ≥0)
    (hC : ∀ i, μi i (jointOuterBall n θ) ≤ (C : ℝ≥0∞))
    (hfin : ∀ i, μi i (jointOuterBall n θ) ≠ ⊤ := fun i => ne_top_of_le_ne_top (by simp) (hC i))
    {Vn wn : ℕ → Eucl[n] → ℝ} {V w : Eucl[n] → ℝ}
    (hVn : ∀ i, ContinuousOn (Vn i) (jointOuterBall n θ))
    (hV : ContinuousOn V (jointOuterBall n θ)) (hVm : Measurable V)
    (hposn : ∀ i, ∀ x ∈ jointOuterBall n θ, 0 ≤ Vn i x)
    (hpos : ∀ x ∈ jointOuterBall n θ, 0 ≤ V x)
    (hVuni : TendstoUniformlyOn Vn V atTop (jointOuterBall n θ))
    (hwn : ∀ i, ContinuousOn (wn i) (jointOuterBall n θ))
    (hw : ContinuousOn w (jointOuterBall n θ))
    (hwuni : TendstoUniformlyOn wn w atTop (jointOuterBall n θ))
    (hres : ∀ (v : Eucl[n]) (φ : Eucl[n] → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ jointInnerBall n θ → (∀ x, 0 ≤ φ x) →
      Tendsto (fun i => (∫ x, wn i x * iteratedFDeriv ℝ 2 φ x ![v, v]) +
        (∫ z : jointOuterBall n θ, (φ z.val * ⟪v, (ν i z).val⟫ ^ 2) * Vn i z.val
          ∂(compactAreaMeasure (μi i) (hfin i) : Measure (jointOuterBall n θ)))) atTop (𝓝 0)) :
    ∃ (τ : FiniteMeasure (PositionNormal (jointOuterBall n θ))) (s : ℕ → ℕ),
      StrictMono s ∧
      LocalWeak (jointInnerBall n θ) (μi ∘ s)
        (jointArea (τ : Measure (PositionNormal (jointOuterBall n θ)))) ∧
      (∑ i, jointDirection (τ : Measure (PositionNormal (jointOuterBall n θ))) V
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) =
        (jointArea (τ : Measure (PositionNormal (jointOuterBall n θ)))).withDensity
          (fun x => ENNReal.ofReal (V x)) ∧
      (∀ (v : Eucl[n]) (φ : C(Eucl[n], ℝ)),
        Tendsto (fun i =>
          ∫ z : jointOuterBall n θ, (φ z.val * ⟪v, (ν (s i) z).val⟫ ^ 2) * Vn (s i) z.val
            ∂(compactAreaMeasure (μi (s i)) (hfin (s i)) : Measure (jointOuterBall n θ)))
          atTop (𝓝 (∫ x, φ x ∂jointDirection
            (τ : Measure (PositionNormal (jointOuterBall n θ))) V v))) ∧
      (∀ (v : Eucl[n]) (φ : Eucl[n] → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ jointInnerBall n θ → (∀ x, 0 ≤ φ x) →
        (∫ x, w x * iteratedFDeriv ℝ 2 φ x ![v, v]) =
          -(∫ x, φ x ∂jointDirection (τ : Measure (PositionNormal (jointOuterBall n θ))) V v)) := by
  let K := jointOuterBall n θ
  let D := jointInnerBall n θ
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let η (i : ℕ) := normalGraphMeasure (compactAreaMeasure (μi i) (hfin i)) (ν i)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hDK : D ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  let : Nonempty (PositionNormal K) :=
    ⟨⟨⟨0, mem_closedBall_self (by positivity : 0 ≤ 11 * θ)⟩,
      ⟨e 0, mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one 0)⟩⟩⟩
  obtain ⟨τ, s, hs, hη, hweak⟩ :=
    exists_joint_graph_subsequence hK hDK μi ν hν C hC hfin
  have hM (i : ℕ) : (η i).mass ≤ C := by
    refine (normalGraphMeasure_mass_le _ (hν i)).trans ?_
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass]
    have h := congrArg (fun μ : Measure Eucl[n] => μ univ)
      (compactAreaMeasure_map (μi i) hK.measurableSet (hfin i))
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    exact h.trans_le (hC i)
  have hVu : TendstoUniformlyOn (fun i => Vn (s i)) V atTop K :=
    fun U hU => hs.tendsto_atTop.eventually (hVuni U hU)
  have hwu : TendstoUniformlyOn (fun i => wn (s i)) w atTop K :=
    fun U hU => hs.tendsto_atTop.eventually (hwuni U hU)
  refine ⟨τ, s, hs, hweak, jointDirection_trace _ e hVm hV hpos, ?_, ?_⟩
  · intro v φ
    have h := integral_jointDirection_tendsto hK hη C (fun i => hM (s i))
      (fun i => hVn (s i)) hV (fun i => hposn (s i)) hpos hVu v φ
    exact h.congr (fun i => integral_normalGraphDirection _ (hν (s i))
      (hVn (s i)) (hposn (s i)) v φ)
  · apply joint_hessian_of_distribution_residual hK hDK volume hη C (fun i => hM (s i))
      (fun i => hVn (s i)) hV (fun i => hposn (s i)) hpos hVu
      (fun i => hwn (s i)) hw hwu
    intro v φ hφ hcs hsD hφpos
    have hh := (hres v φ hφ hcs hsD hφpos).comp hs.tendsto_atTop
    exact hh.congr (fun i => congrArg ((∫ x, wn (s i) x * iteratedFDeriv ℝ 2 φ x ![v, v]) + ·)
      (integral_normalGraphDirection _ (hν (s i)) (hVn (s i)) (hposn (s i)) v
        ⟨φ, hφ.continuous⟩).symm)

end YauGap.Limit
