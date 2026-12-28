module

public import YauGap.Limit.JointContradiction
public import YauGap.Limit.RescaledRankOne

/-! # Interface from covariant chart tests to the local blow-up contradiction -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Function MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace

variable {n : ℕ}
local notation "Eucl[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

/-- The exact covariant identities and geometric estimates on the
rescaled coordinate patch. The fields are the weak gradient pairing, the
regular covariant Hessian evaluation, and the Christoffel contraction.
The jump covector is represented by `conormal` in Euclidean coordinates. -/
structure CovariantBlowupTests (n : ℕ) (θ : ℝ) (μ : ℕ → Measure Eucl[n])
    (hfin : ∀ i, μ i (jointOuterBall n θ) ≠ ⊤) (w V : ℕ → Eucl[n] → ℝ) where
  density : ℕ → Eucl[n] → ℝ
  conormal : ℕ → jointOuterBall n θ → Eucl[n]
  grad : Eucl[n] → ℕ → Eucl[n] → ℝ
  hess : Eucl[n] → ℕ → Eucl[n] → ℝ
  christoffel : Eucl[n] → ℕ → Eucl[n] → ℝ
  measurable_density : ∀ i, Measurable (density i)
  smooth_density : ∀ i x, x ∈ jointInnerBall n θ → ContDiffAt ℝ ∞ (density i) x
  density_ne_zero : ∀ i x, x ∈ jointInnerBall n θ → density i x ≠ 0
  density_limit : TendstoUniformlyOn density (fun _ => 1) atTop (jointOuterBall n θ)
  measurable_conormal : ∀ i, Measurable (conormal i)
  conormal_limit : TendstoUniformly (fun i z => ‖conormal i z‖) (fun _ => 1) atTop
  hess_L2 : ∀ v i, MemLp (hess v i) 2 (volume.restrict (jointOuterBall n θ))
  hess_energy : ∀ v, Tendsto (fun i =>
    ∫ x in (jointOuterBall n θ), hess v i x ^ 2) atTop (𝓝 0)
  christoffel_small : ∀ v ε, 0 < ε → ∀ᶠ i in atTop,
    ∀ᵐ x ∂(volume.restrict (jointOuterBall n θ)), ‖christoffel v i x‖ ≤ ε
  weak_first : ∀ v i (ψ : Eucl[n] → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ jointInnerBall n θ →
    (∫ x in (jointOuterBall n θ), w i x * fderiv ℝ ψ x v) =
      -(∫ x in (jointOuterBall n θ), grad v i x * ψ x)
  weak_covariant : ∀ v i (ψ : Eucl[n] → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ jointInnerBall n θ →
    -(∫ x in (jointOuterBall n θ), grad v i x *
      (fderiv ℝ ψ x v * density i x + ψ x * fderiv ℝ (density i) x v)) -
      (∫ x in (jointOuterBall n θ), christoffel v i x * ψ x * density i x) =
      (∫ x in (jointOuterBall n θ), hess v i x * ψ x * density i x) -
        (∫ z : jointOuterBall n θ, (V i z.val * ⟪v, conormal i z⟫ ^ 2) * ψ z.val
          ∂(compactAreaMeasure (μ i) (hfin i) : Measure (jointOuterBall n θ)))

/-- Exact covariant tests imply the Euclidean rank-one residual used in
the blow-up contradiction. The closed outer ball is used solely to bound
volume and area, so no boundary mass hypothesis is needed. -/
theorem CovariantBlowupTests.residual {θ : ℝ} (hθ : 0 < θ)
    {μ : ℕ → Measure Eucl[n]} {hfin : ∀ i, μ i (jointOuterBall n θ) ≠ ⊤}
    {w V : ℕ → Eucl[n] → ℝ} (T : CovariantBlowupTests n θ μ hfin w V)
    (C : ℝ≥0) (hC : ∀ i, μ i (jointOuterBall n θ) ≤ (C : ℝ≥0∞))
    (hV : ∀ i, ContinuousOn (V i) (jointOuterBall n θ))
    {L : ℝ} (hL : 0 ≤ L) (hVL : ∀ᶠ i in atTop, ∀ x ∈ jointOuterBall n θ, ‖V i x‖ ≤ L)
    (e : sphere (0 : Eucl[n]) 1) (v : Eucl[n])
    {φ : Eucl[n] → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hs : tsupport φ ⊆ jointInnerBall n θ) :
    Tendsto (fun i => (∫ x, w i x * iteratedFDeriv ℝ 2 φ x ![v, v]) +
        (∫ z : jointOuterBall n θ, (φ z.val * ⟪v, (unitConormal e (T.conormal i z)).val⟫ ^ 2) *
          V i z.val ∂(compactAreaMeasure (μ i) (hfin i) : Measure (jointOuterBall n θ))))
      atTop (𝓝 0) := by
  let K := jointOuterBall n θ
  let D := jointInnerBall n θ
  let m (i : ℕ) : Measure K := compactAreaMeasure (μ i) (hfin i)
  let dx : Measure Eucl[n] := volume.restrict K
  have hK : IsCompact K := isCompact_closedBall _ _
  have hDK : D ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  let : IsFiniteMeasure dx := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let : ∀ i, IsFiniteMeasure (m i) := fun i => inferInstanceAs
    (IsFiniteMeasure ((compactAreaMeasure (μ i) (hfin i) : FiniteMeasure K) : Measure K))
  have hm : ∀ᶠ i in atTop, (m i).real univ ≤ (C : ℝ) := by
    refine Eventually.of_forall ?_
    intro i
    have ha := congrArg (fun η : Measure Eucl[n] => η univ)
      (compactAreaMeasure_map (μ i) hK.measurableSet (hfin i))
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at ha
    rw [measureReal_def]
    change ((compactAreaMeasure (μ i) (hfin i) : Measure K) univ).toReal ≤ _
    rw [ha, ← ENNReal.coe_toReal]
    exact ENNReal.toReal_mono (by simp) (hC i)
  have hv (i : ℕ) : Measurable (fun z : K => V i z.val) :=
    (continuousOn_iff_continuous_domRestrict.mp (hV i)).measurable
  have h := rank_one_residual_of_covariant_chart_tests dx m (Subtype.val : K → Eucl[n])
    measurable_subtypeVal D e v hv T.measurable_conormal hL
    (hVL.mono fun i hi z => hi z.val z.property) hm T.smooth_density T.density_ne_zero
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp T.density_limit) T.conormal_limit
    T.measurable_density (T.hess_L2 v) (T.hess_energy v) (T.christoffel_small v)
    (T.weak_first v) (T.weak_covariant v) hφ hcs hs
  refine h.congr ?_
  intro i
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    have hz : x ∉ support (iteratedFDeriv ℝ 2 φ) :=
      fun hmem => hx (hDK (hs (support_iteratedFDeriv_subset 2 hmem)))
    simp [notMem_support.mp hz]


/-- The positive-mass blow-up contradicts the sampling conclusion once
the exact rescaled covariant identities and their geometric bounds have
been established. The Euclidean residual is derived internally. -/
theorem no_local_blowup_of_covariant_chart_tests {θ : ℝ} (hθ : 0 < θ)
    {U K₀ : Set Eucl[n]} (hU : IsOpen U) (hUD : U ⊆ jointInnerBall n θ)
    (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    (μi : ℕ → Measure Eucl[n]) (C : ℝ≥0)
    (hC : ∀ i, μi i (jointOuterBall n θ) ≤ (C : ℝ≥0∞))
    (hfin : ∀ i, μi i (jointOuterBall n θ) ≠ ⊤)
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
    (T : CovariantBlowupTests n θ μi hfin wn Vn) : False := by
  let K := jointOuterBall n θ
  let e : sphere (0 : Eucl[n]) 1 :=
    ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0, mem_sphere_zero_iff_norm.mpr
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one 0)⟩
  let ν (i : ℕ) (z : K) := unitConormal e (T.conormal i z)
  have hν (i : ℕ) : Measurable (ν i) := (measurable_unitConormal e).comp (T.measurable_conormal i)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbounded : Bornology.IsBounded ((norm ∘ V) '' K) :=
    (hK.image_of_continuousOn hV.norm).isBounded
  obtain ⟨B, hB⟩ := hbounded.exists_norm_le
  have hVuni' := Metric.tendstoUniformlyOn_iff.mp hVuni 1 zero_lt_one
  have hVL : ∀ᶠ i in atTop, ∀ x ∈ K, ‖Vn i x‖ ≤ max B 0 + 1 := by
    filter_upwards [hVuni'] with i hi x hx
    have hb : ‖V x‖ ≤ max B 0 := (by simpa using hB _ ⟨x, hx, rfl⟩ : ‖V x‖ ≤ B).trans
      (le_max_left _ _)
    exact (norm_le_norm_add_norm_sub (V x) (Vn i x)).trans
      (add_le_add hb (by simpa [dist_eq_norm] using (hi x hx).le))
  apply no_local_blowup_of_rank_one_jump_tests hθ hU hUD hK₀ hK₀U μi ν hν C hC hfin
    m hm hmass hVn hV hVm hposn hpos hVlow hVuni hwn hw hwm hwuni
    r ε hr hε hr0 hε0 A hbad N hN C₀ hC₀fin hC₀
  intro v φ hφ hcs hs _
  exact T.residual hθ C hC hVn (by positivity) hVL e v hφ hcs hs

end YauGap.Limit
