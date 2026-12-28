module

public import YauGap.Limit.JointWeak
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Joint position and normal measures for rank-one jumps -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The position ranges over a closed region and the normal is a unit vector. -/
abbrev PositionNormal (K : Set E) := K × sphere (0 : E) 1

/-- Return the ambient position of a point and normal. -/
def jointPosition {K : Set E} (z : PositionNormal K) : E := z.1.val

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_jointPosition {K : Set E} : Continuous (jointPosition (K := K)) :=
  continuous_subtypeVal.comp continuous_fst

/-- Graph lift of the area measure with its given measurable unit normal. -/
def normalGraphMeasure {K : Set E} (μ : FiniteMeasure K) (ν : K → sphere (0 : E) 1) :
    FiniteMeasure (PositionNormal K) :=
  μ.map (fun x => (x, ν x))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem normalGraphMeasure_mass_le {K : Set E} (μ : FiniteMeasure K)
    {ν : K → sphere (0 : E) 1} (hν : Measurable ν) :
    (normalGraphMeasure μ ν).mass ≤ μ.mass :=
  FiniteMeasure.mass_map_le (measurable_id.prodMk hν).aemeasurable

/-- The area is the position marginal, independent of any choice of sign
for the normal. -/
def jointArea {K : Set E} (η : Measure (PositionNormal K)) : Measure E :=
  η.map jointPosition

theorem jointArea_normalGraphMeasure {K : Set E} (μ : FiniteMeasure K)
    {ν : K → sphere (0 : E) 1} (hν : Measurable ν) :
    jointArea (normalGraphMeasure μ ν : Measure (PositionNormal K)) =
      (μ : Measure K).map Subtype.val := by
  have hg : Measurable (fun x : K => (x, ν x)) := measurable_id.prodMk hν
  rw [jointArea, normalGraphMeasure, FiniteMeasure.toMeasure_map,
    Measure.map_map continuous_jointPosition.measurable hg]
  rfl

/-- Restrict an ambient area measure to a compact region by pulling it back to
the subtype. This agrees exactly with the ambient restriction after pushing forward. -/
def compactAreaMeasure (μ : Measure E) {K : Set E} (hμ : μ K ≠ ⊤) :
    FiniteMeasure K :=
  ⟨(μ.restrict K).comap Subtype.val, by
    let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hμ
    infer_instance⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem compactAreaMeasure_map (μ : Measure E) {K : Set E} (hK : MeasurableSet K) (hμ : μ K ≠ ⊤) :
    (compactAreaMeasure μ hμ : Measure K).map Subtype.val = μ.restrict K := by
  change ((μ.restrict K).comap ((↑) : K → E)).map Subtype.val = μ.restrict K
  rw [map_comap_subtypeVal hK,
    Measure.restrict_restrict_of_subset Subset.rfl]

/-- The nonnegative directional measure associated with the weighted rank-one
tensor of unit normals under the joint measure. -/
def jointDirection {K : Set E} (η : Measure (PositionNormal K)) (V : E → ℝ) (v : E) :
    Measure E :=
  (η.withDensity (fun z => ENNReal.ofReal (V (jointPosition z) * ⟪v, z.2.val⟫ ^ 2))).map
    jointPosition

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_jointNormalSq {K : Set E} (v : E) :
    Continuous (fun z : PositionNormal K => ⟪v, z.2.val⟫ ^ 2) :=
  (continuous_const.inner (continuous_subtypeVal.comp continuous_snd)).pow 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_jointWeight {K : Set E} {V : E → ℝ} (hV : ContinuousOn V K) :
    Continuous (V ∘ jointPosition (K := K)) :=
  (continuousOn_iff_continuous_domRestrict.mp hV).comp continuous_fst

private theorem measurable_jointDirWeight {K : Set E} {V : E → ℝ} (hV : ContinuousOn V K) (v : E) :
    Measurable (fun z : PositionNormal K => ENNReal.ofReal (V (jointPosition z) * ⟪v, z.2.val⟫ ^ 2)) :=
  ((continuous_jointWeight hV).mul (continuous_jointNormalSq v)).measurable.ennreal_ofReal

/-- On an actual graph lift, each direction is the pushforward of the
corresponding rank-one density on the original area measure. -/
theorem jointDirection_normalGraphMeasure {K : Set E} (μ : FiniteMeasure K)
    {ν : K → sphere (0 : E) 1} (hν : Measurable ν) {V : E → ℝ} (hV : ContinuousOn V K) (v : E) :
    jointDirection (normalGraphMeasure μ ν : Measure (PositionNormal K)) V v =
      ((μ : Measure K).withDensity (fun x => ENNReal.ofReal (V x.val * ⟪v, (ν x).val⟫ ^ 2))).map
        Subtype.val := by
  ext s hs
  let p (z : PositionNormal K) := ENNReal.ofReal (V (jointPosition z) * ⟪v, z.2.val⟫ ^ 2)
  have hm := (continuous_jointPosition (K := K)).measurable
  have hg : Measurable (fun x : K => (x, ν x)) := measurable_id.prodMk hν
  have hp : Measurable p := measurable_jointDirWeight hV v
  change ((↑(normalGraphMeasure μ ν) : Measure (PositionNormal K)).withDensity p).map
    jointPosition s = _
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs),
    normalGraphMeasure, FiniteMeasure.toMeasure_map,
    setLIntegral_map (hm hs) hp hg,
    Measure.map_apply measurable_subtypeVal hs, withDensity_apply _ (measurable_subtypeVal hs)]
  rfl

/-- Parseval's identity on the unit sphere gives the exact measure trace for
any orthonormal basis. -/
theorem jointDirection_trace {ι : Type*} [Fintype ι] {K : Set E}
    (η : Measure (PositionNormal K)) (e : OrthonormalBasis ι ℝ E)
    {V : E → ℝ} (hV : Measurable V) (hVc : ContinuousOn V K)
    (hpos : ∀ x ∈ K, 0 ≤ V x) :
    (∑ i, jointDirection η V (e i)) =
      (jointArea η).withDensity (fun x => ENNReal.ofReal (V x)) := by
  ext s hs
  let g (i : ι) (z : PositionNormal K) := ENNReal.ofReal (V (jointPosition z) * ⟪e i, z.2.val⟫ ^ 2)
  have hm := (continuous_jointPosition (K := K)).measurable
  rw [sum_apply]
  simp only [jointDirection, Measure.map_apply hm hs, withDensity_apply _ (hm hs)]
  change (∑ i, ∫⁻ z in jointPosition ⁻¹' s, g i z ∂η) = _
  rw [← lintegral_finsetSum _ (fun i _ => measurable_jointDirWeight hVc (e i))]
  rw [withDensity_apply _ hs, jointArea, setLIntegral_map hs hV.ennreal_ofReal hm]
  apply lintegral_congr
  intro z
  change (∑ i, g i z) = ENNReal.ofReal (V (jointPosition z))
  unfold g
  have hn : ‖z.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.property
  have hVz : 0 ≤ V (jointPosition z) := hpos _ z.1.property
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hVz (sq_nonneg (⟪e i, z.2.val⟫ : ℝ))),
    ← Finset.mul_sum, e.sum_sq_inner_right, hn, one_pow, mul_one]

/-- Evaluating the positive directional measure on a continuous test is
integration of the corresponding scalar rank-one pairing on the joint space. -/
theorem integral_jointDirection {K : Set E} (η : Measure (PositionNormal K))
    {V : E → ℝ} (hV : ContinuousOn V K) (hpos : ∀ x ∈ K, 0 ≤ V x) (v : E) (φ : C(E, ℝ)) :
    (∫ x, φ x ∂jointDirection η V v) =
      ∫ z, (φ (jointPosition z) * ⟪v, z.2.val⟫ ^ 2) * V (jointPosition z) ∂η := by
  let g (z : PositionNormal K) := ENNReal.ofReal (V (jointPosition z) * ⟪v, z.2.val⟫ ^ 2)
  change (∫ x, φ x ∂(η.withDensity g).map jointPosition) = _
  rw [integral_map continuous_jointPosition.measurable.aemeasurable
    φ.continuous.measurable.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_jointDirWeight hV v)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  have hVz : 0 ≤ V (jointPosition z) := hpos _ z.1.property
  rw [ENNReal.toReal_ofReal (mul_nonneg hVz (sq_nonneg (⟪v, z.2.val⟫ : ℝ))), smul_eq_mul]
  ring

/-- The same weakly convergent joint sequence yields convergence of all the
directional jump tests, with a uniformly varying height factor. -/
theorem integral_jointDirection_tendsto {K : Set E} (hK : IsCompact K)
    {η : ℕ → FiniteMeasure (PositionNormal K)} {τ : FiniteMeasure (PositionNormal K)}
    (hη : Tendsto η atTop (𝓝 τ)) (C : ℝ≥0) (hC : ∀ i, (η i).mass ≤ C)
    {Vn : ℕ → E → ℝ} {V : E → ℝ}
    (hVn : ∀ i, ContinuousOn (Vn i) K) (hV : ContinuousOn V K)
    (hposn : ∀ i, ∀ x ∈ K, 0 ≤ Vn i x) (hpos : ∀ x ∈ K, 0 ≤ V x)
    (huni : TendstoUniformlyOn Vn V atTop K) (v : E) (φ : C(E, ℝ)) :
    Tendsto (fun i => ∫ x, φ x ∂jointDirection (η i : Measure (PositionNormal K)) (Vn i) v)
      atTop (𝓝 (∫ x, φ x ∂jointDirection (τ : Measure (PositionNormal K)) V v)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let a : PositionNormal K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => φ (jointPosition z) * ⟪v, z.2.val⟫ ^ 2,
      (φ.continuous.comp continuous_jointPosition).mul (continuous_jointNormalSq v)⟩
  let b (i : ℕ) : PositionNormal K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨Vn i ∘ jointPosition, continuous_jointWeight (hVn i)⟩
  let d : PositionNormal K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨V ∘ jointPosition, continuous_jointWeight hV⟩
  have hb : Tendsto b atTop (𝓝 d) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    exact (tendstoUniformlyOn_univ.mp ((huni.comp jointPosition).mono
      (fun z _ => z.1.property)))
  have hab := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((tendsto_const_nhds (x := a)).mul hb)
  have ht := finiteMeasure_integral_tendsto_of_uniformly hη C hC hab
  simp_rw [integral_jointDirection _ (hVn _) (hposn _) v φ]
  rw [integral_jointDirection _ hV hpos v φ]
  exact ht

end YauGap.Limit
