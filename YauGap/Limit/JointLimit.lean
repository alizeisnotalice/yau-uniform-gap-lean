module

public import YauGap.Limit.JointHessian
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Distributional limits of the lifted jump measures -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integration against actual rank-one jump data is the directional test on its graph lift. -/
theorem integral_normalGraphDirection {K : Set E} (μ : FiniteMeasure K)
    {ν : K → sphere (0 : E) 1} (hν : Measurable ν)
    {V : E → ℝ} (hV : ContinuousOn V K) (hpos : ∀ x ∈ K, 0 ≤ V x) (v : E) (φ : C(E, ℝ)) :
    (∫ x, φ x ∂jointDirection (normalGraphMeasure μ ν : Measure (PositionNormal K)) V v) =
      ∫ z : K, (φ z.val * ⟪v, (ν z).val⟫ ^ 2) * V z.val ∂(μ : Measure K) := by
  rw [integral_jointDirection _ hV hpos v φ, normalGraphMeasure, FiniteMeasure.toMeasure_map]
  have hg : Measurable (fun x : K => (x, ν x)) := measurable_id.prodMk hν
  have hnormal : Continuous (fun (z : PositionNormal K) => ⟪v, z.2.val⟫ ^ 2) :=
    (continuous_const.inner (continuous_subtypeVal.comp continuous_snd)).pow 2
  have hVc : Continuous (V ∘ jointPosition (K := K)) :=
    (continuousOn_iff_continuous_domRestrict.mp hV).comp continuous_fst
  have hc : Continuous (fun z : PositionNormal K =>
        φ (jointPosition z) * ⟪v, z.2.val⟫ ^ 2 * V (jointPosition z)) :=
    ((φ.continuous.comp continuous_jointPosition).mul hnormal).mul hVc
  exact integral_map hg.aemeasurable hc.measurable.aestronglyMeasurable

/-- Uniform convergence on a compact region suffices for the ambient volume
test, provided the fixed multiplier vanishes outside the region. -/
theorem compact_volume_test_tendsto {K : Set E} (hK : IsCompact K)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] {w : ℕ → E → ℝ} {u g : E → ℝ}
    (hw : ∀ i, ContinuousOn (w i) K) (hu : ContinuousOn u K)
    (huni : TendstoUniformlyOn w u atTop K) (hg : Continuous g) (hgs : support g ⊆ K) :
    Tendsto (fun i => ∫ x, w i x * g x ∂μ) atTop (𝓝 (∫ x, u x * g x ∂μ)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let η := compactAreaMeasure μ hK.measure_ne_top
  let f (i : ℕ) : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => w i x.val, continuousOn_iff_continuous_domRestrict.mp (hw i)⟩
  let f₀ : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => u x.val, continuousOn_iff_continuous_domRestrict.mp hu⟩
  let b : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => g x.val, hg.comp continuous_subtypeVal⟩
  have hf : Tendsto f atTop (𝓝 f₀) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp huni)
  have ht := finiteMeasure_integral_tendsto_of_uniformly
    (η := fun _ => η) (τ := η) tendsto_const_nhds η.mass (fun _ => le_rfl)
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hf.mul (tendsto_const_nhds (x := b))))
  have he (a : E → ℝ) :
      (∫ x : K, a x.val * g x.val ∂(η : Measure K)) = ∫ x, a x * g x ∂μ := by
    change (∫ x : K, a x.val * g x.val ∂(μ.restrict K).comap Subtype.val) = _
    rw [integral_subtype_comap hK.measurableSet (fun x => a x * g x),
      Measure.restrict_restrict_of_subset Subset.rfl,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [notMem_support.mp (fun h => hx (hgs h)), mul_zero]
  change Tendsto (fun i => ∫ x : K, w i x.val * g x.val ∂(η : Measure K))
    atTop (𝓝 (∫ x : K, u x.val * g x.val ∂(η : Measure K))) at ht
  simpa only [he] using ht

/-- The weak joint limit, together with a vanishing residual on genuine
distributional tests, gives all the directional Hessian identities. -/
theorem joint_hessian_of_distribution_residual {K D : Set E} (hK : IsCompact K) (hDK : D ⊆ K)
    (vol : Measure E) [IsLocallyFiniteMeasure vol]
    {η : ℕ → FiniteMeasure (PositionNormal K)} {τ : FiniteMeasure (PositionNormal K)}
    (hη : Tendsto η atTop (𝓝 τ)) (C : ℝ≥0) (hC : ∀ i, (η i).mass ≤ C)
    {Vn wn : ℕ → E → ℝ} {V w : E → ℝ}
    (hVn : ∀ i, ContinuousOn (Vn i) K) (hV : ContinuousOn V K)
    (hposn : ∀ i, ∀ x ∈ K, 0 ≤ Vn i x) (hpos : ∀ x ∈ K, 0 ≤ V x)
    (hVuni : TendstoUniformlyOn Vn V atTop K)
    (hwn : ∀ i, ContinuousOn (wn i) K) (hw : ContinuousOn w K)
    (hwuni : TendstoUniformlyOn wn w atTop K)
    (hres : ∀ (v : E) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      Tendsto (fun i =>
        (∫ x, wn i x * iteratedFDeriv ℝ 2 φ x ![v, v] ∂vol) +
          (∫ x, φ x ∂jointDirection (η i : Measure (PositionNormal K)) (Vn i) v)) atTop (𝓝 0)) :
    ∀ (v : E) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (∫ x, w x * iteratedFDeriv ℝ 2 φ x ![v, v] ∂vol) =
        -(∫ x, φ x ∂jointDirection (τ : Measure (PositionNormal K)) V v) := by
  intro v φ hφ hcs hs hφpos
  let g (x : E) := iteratedFDeriv ℝ 2 φ x ![v, v]
  have hg : Continuous g := by
    unfold g
    have h := hφ.continuous_iteratedFDeriv (m := 2) (by simp)
    fun_prop
  have hgs : support g ⊆ K := by
    intro x hx
    have hm : x ∈ support (iteratedFDeriv ℝ 2 φ) :=
      mem_support.mpr fun h => hx (by simp [g, h])
    exact hDK (hs (support_iteratedFDeriv_subset 2 hm))
  have htw := compact_volume_test_tendsto hK vol hwn hw hwuni hg hgs
  have htV := integral_jointDirection_tendsto hK hη C hC hVn hV hposn hpos hVuni v
    ⟨φ, hφ.continuous⟩
  have hzero := tendsto_nhds_unique (htw.add htV) (hres v φ hφ hcs hs hφpos)
  exact eq_neg_of_add_eq_zero_left hzero

/-- A single subsequence extracted on a compact closed region gives all
directional measures and the local area limit. The ambient areas need only
have uniformly bounded masses of the compact region. -/
theorem exists_joint_graph_subsequence {K D : Set E} (hK : IsCompact K) (hDK : D ⊆ K)
    [Nonempty (PositionNormal K)] (μ : ℕ → Measure E)
    (ν : ℕ → K → sphere (0 : E) 1) (hν : ∀ i, Measurable (ν i))
    (C : ℝ≥0) (hC : ∀ i, μ i K ≤ C)
    (hfin : ∀ i, μ i K ≠ ⊤ := fun i => ne_top_of_le_ne_top (by simp) (hC i)) :
    ∃ (τ : FiniteMeasure (PositionNormal K)) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun i => normalGraphMeasure (compactAreaMeasure (μ (s i)) (hfin (s i))) (ν (s i)))
        atTop (𝓝 τ) ∧
      LocalWeak D (μ ∘ s) (jointArea (τ : Measure (PositionNormal K))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let η (i : ℕ) := normalGraphMeasure (compactAreaMeasure (μ i) (hfin i)) (ν i)
  have hm (i : ℕ) : (η i).mass ≤ C := by
    refine (normalGraphMeasure_mass_le _ (hν i)).trans ?_
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass]
    have h := congrArg (fun m : Measure E => m univ)
      (compactAreaMeasure_map (μ i) hK.measurableSet (hfin i))
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    exact h.trans_le (hC i)
  obtain ⟨τ, s, hs, hη⟩ := finiteMeasure_weak_subsequence η C hm
  refine ⟨τ, s, hs, hη, ?_⟩
  have hweak := finiteMeasure_map_localWeak D hη continuous_jointPosition
  have harea (i : ℕ) : jointArea (η i : Measure (PositionNormal K)) = (μ i).restrict K := by
    rw [show η i = normalGraphMeasure (compactAreaMeasure (μ i) (hfin i)) (ν i) from rfl,
      jointArea_normalGraphMeasure _ (hν i), compactAreaMeasure_map _ hK.measurableSet]
  intro φ hφ hφD hφJ
  have hsup : support (fun x => ENNReal.ofReal (φ x)) ⊆ K := by
    intro x hx
    apply hDK (hφD (subset_closure ?_))
    exact mem_support.mpr (fun he => hx (by simp [he]))
  have hh := hweak φ hφ hφD hφJ
  change Tendsto (fun i =>
    ∫⁻ x, ENNReal.ofReal (φ x) ∂jointArea (η (s i) : Measure (PositionNormal K))) atTop _ at hh
  simp_rw [harea, setLIntegral_eq_of_support_subset hsup] at hh
  exact hh

end YauGap.Limit
