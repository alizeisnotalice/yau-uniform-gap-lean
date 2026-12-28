module

public import YauGap.Hodge.PowerDensity
public import YauGap.Limit.PoissonJet

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- The unit round sphere as a compact topological space. -/
abbrev RoundSphere (n : ℕ) := sphere (0 : LocalAmbient n) 1

/-- Round volume on the sphere subtype. -/
def roundVolume (n : ℕ) : Measure (RoundSphere n) :=
  (μHE[n + 1] : Measure (LocalAmbient n)).comap Subtype.val

theorem map_roundVolume (n : ℕ) : (roundVolume n).map Subtype.val = sphereVolume n := by
  rw [roundVolume, map_comap_subtypeVal isClosed_sphere.measurableSet]
  change (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) =
    (μHE[n + 1] : Measure (LocalAmbient n)).restrict {q | ‖q‖ = 1}
  congr 1
  ext q
  simp

theorem roundVolume_univ (n : ℕ) : roundVolume n univ = sphereVolume n univ := by
  rw [← map_roundVolume, Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ]

instance finite_roundVolume (n : ℕ) : IsFiniteMeasure (roundVolume n) := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  exact ⟨by rw [roundVolume_univ]; exact measure_lt_top _ _⟩

theorem roundVolume_mass_pos (n : ℕ) : 0 < (roundVolume n).real univ := by
  rw [Measure.real, roundVolume_univ]
  exact sphereVolume_mass_pos n

/-- Restriction of a continuous real function to the unit sphere. -/
def roundRestrict (f : LocalAmbient n → ℝ) (hf : Continuous f) : C(RoundSphere n, ℝ) :=
  ⟨f ∘ Subtype.val, hf.comp continuous_subtypeVal⟩

theorem integral_roundRestrict (f : LocalAmbient n → ℝ) (hf : Continuous f) :
    (∫ q, roundRestrict f hf q ∂roundVolume n) = ∫ q, f q ∂sphereVolume n := by
  rw [← map_roundVolume, integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The spherical volume integral as a continuous functional on continuous scalar data. -/
def roundIntegral (n : ℕ) : C(RoundSphere n, ℝ) →L[ℝ] ℝ := by
  let L : C(RoundSphere n, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ q, f q ∂roundVolume n
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun k f => integral_const_mul k f }
  refine L.mkContinuous ((roundVolume n).real univ) fun f => ?_
  change ‖∫ q, f q ∂roundVolume n‖ ≤ _
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun q => f.norm_coe_le_norm q)

/-- Spherical averaging as a continuous linear functional. -/
def roundAverage (n : ℕ) : C(RoundSphere n, ℝ) →L[ℝ] ℝ :=
  ((roundVolume n).real univ)⁻¹ • roundIntegral n

theorem roundAverage_apply (f : C(RoundSphere n, ℝ)) :
    roundAverage n f = ((∫ q, f q ∂roundVolume n) / (roundVolume n).real univ) := by
  change ((roundVolume n).real univ)⁻¹ * (∫ q, f q ∂roundVolume n) = _
  rw [div_eq_mul_inv, mul_comm]

theorem roundAverage_one (n : ℕ) : roundAverage n 1 = 1 := by
  rw [roundAverage_apply]
  change (∫ _ : RoundSphere n, (1 : ℝ) ∂roundVolume n) / (roundVolume n).real univ = _
  rw [integral_const, smul_eq_mul, mul_one, div_self (roundVolume_mass_pos n).ne']

def centerRoundMap (n : ℕ) : C(RoundSphere n, ℝ) →L[ℝ] C(RoundSphere n, ℝ) :=
  ContinuousLinearMap.id ℝ _ - (roundAverage n).smulRight 1

theorem centerRoundMap_apply (f : C(RoundSphere n, ℝ)) (q : RoundSphere n) :
    centerRoundMap n f q = f q - roundAverage n f := by
  change f q - roundAverage n f * 1 = _
  rw [mul_one]

theorem roundAverage_centerRoundMap (f : C(RoundSphere n, ℝ)) :
    roundAverage n (centerRoundMap n f) = 0 := by
  change roundAverage n (f - roundAverage n f • 1) = 0
  rw [map_sub, map_smul, roundAverage_one, smul_eq_mul, mul_one, sub_self]

/-- Coordinate linear functions, with arbitrary ambient covectors, on the sphere. -/
def zonalLinear (n : ℕ) : LocalAmbient n →ₗ[ℝ] C(RoundSphere n, ℝ) where
  toFun u := roundRestrict (fun q => ⟪u, q⟫_ℝ) (innerSL ℝ u).continuous
  map_add' := by
    intro u v
    apply ContinuousMap.ext
    intro q
    exact inner_add_left u v q.val
  map_smul' := by
    intro a u
    apply ContinuousMap.ext
    intro q
    exact real_inner_smul_left u q.val a

theorem zonalLinear_powerSpan_dense (n : ℕ) :
    (powerSpan (zonalLinear n).range).topologicalClosure = ⊤ := by
  apply powerSpan_topologicalClosure_eq_top
  intro x y hxy
  let u : LocalAmbient n := x.val - y.val
  refine ⟨zonalLinear n u, LinearMap.mem_range_self _ u, ?_⟩
  intro h
  have he : ⟪u, u⟫_ℝ = 0 := by
    change ⟪u, x.val - y.val⟫_ℝ = 0
    rw [inner_sub_right]
    change ⟪u, x.val⟫_ℝ = ⟪u, y.val⟫_ℝ at h
    rw [h, sub_self]
  exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp he)))

end

end YauGap.Hodge
