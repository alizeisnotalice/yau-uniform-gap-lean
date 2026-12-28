module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import YauGap.Geometry.RoundSphere

@[expose] public section

open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angular radius on the unit sphere, extended to the ambient space. -/
noncomputable def normalChainAngularRadius (x y : E) : ℝ := Real.arccos ⟪x, y⟫_ℝ

/-- `sin(radius)` times the radial unit vector on the unit sphere, written
in ambient coordinates so its values are defined at both poles. -/
noncomputable def normalChainRadialVector (x y : E) : E := ⟪x, y⟫_ℝ • y - x

theorem normal_chain_radial_vector_eq_roundProjection (x y : E) :
    normalChainRadialVector x y = -Geometry.roundProjection y x := by
  rw [normalChainRadialVector, Geometry.roundProjection, neg_sub]

/-- The derivative of angular radius on a tangent vector away from the poles. -/
noncomputable def normalChainAngularDifferential (x y v : E) : ℝ :=
  -⟪x, v⟫_ℝ / Real.sin (normalChainAngularRadius x y)

/-- The radial unit vector away from the poles. Its totalized value at a
pole is zero, where the rank-one term of the smooth cutoff vanishes. -/
noncomputable def normalChainRadialUnit (x y : E) : E :=
  (Real.sin (normalChainAngularRadius x y))⁻¹ • normalChainRadialVector x y

theorem normal_chain_radial_vector_norm (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖normalChainRadialVector x y‖ = Real.sin (normalChainAngularRadius x y) := by
  let u : ℝ := ⟪x, y⟫_ℝ
  have hN : ‖normalChainRadialVector x y‖ ^ 2 = 1 - u ^ 2 := by
    rw [normalChainRadialVector, norm_sub_sq_real, norm_smul, real_inner_smul_left,
      real_inner_comm x y, Real.norm_eq_abs, hx, hy, mul_one, sq_abs]
    change u ^ 2 - 2 * (u * u) + 1 ^ 2 = _
    ring
  rw [normalChainAngularRadius, Real.sin_arccos, ← hN, Real.sqrt_sq (norm_nonneg _)]

theorem normal_chain_radial_vector_tangent (x y : E) (hy : ‖y‖ = 1) :
    ⟪normalChainRadialVector x y, y⟫_ℝ = 0 := by
  rw [normal_chain_radial_vector_eq_roundProjection, inner_neg_left,
    real_inner_comm y (Geometry.roundProjection y x), Geometry.inner_roundProjection_eq_zero hy,
    neg_zero]

theorem normal_chain_radial_unit_norm (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ⟪x, y⟫_ℝ ∈ Set.Ioo (-1) 1) : ‖normalChainRadialUnit x y‖ = 1 := by
  have hs : 0 < Real.sin (normalChainAngularRadius x y) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hu.2) (Real.arccos_lt_pi.mpr hu.1)
  rw [normalChainRadialUnit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    normal_chain_radial_vector_norm x y hx hy, inv_mul_cancel₀ hs.ne']

theorem normal_chain_angular_differential_as_inner (x y v : E) (hv : ⟪y, v⟫_ℝ = 0) :
    normalChainAngularDifferential x y v = ⟪normalChainRadialUnit x y, v⟫_ℝ := by
  simp only [normalChainAngularDifferential, normalChainRadialUnit, normalChainRadialVector,
    real_inner_smul_left, inner_sub_left, hv, mul_zero, zero_sub]
  exact div_eq_inv_mul _ _

private theorem radial_inner_derivative (x : E) {γ : ℝ → E} {v : E} {t : ℝ}
    (hγ : HasDerivAt γ v t) : HasDerivAt (fun s => ⟪x, γ s⟫_ℝ) ⟪x, v⟫_ℝ t := by
  simpa only [inner_zero_left, add_zero] using HasDerivAt.inner ℝ (hasDerivAt_const t x) hγ

theorem normal_chain_angular_radius_derivative (x : E) (γ : ℝ → E) (v : E) (t : ℝ)
    (hγ : HasDerivAt γ v t) (hu : ⟪x, γ t⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun s => normalChainAngularRadius x (γ s))
      (normalChainAngularDifferential x (γ t) v) t := by
  have hC := (Real.hasDerivAt_arccos hu.1.ne' hu.2.ne).comp t (radial_inner_derivative x hγ)
  simpa only [normalChainAngularRadius, normalChainAngularDifferential, Real.sin_arccos,
    Function.comp_def, neg_mul, one_div, inv_mul_eq_div, neg_div] using hC

/-- For any differentiable curve with tangent `v`, pair the derivative of
the spherical radial test field with a tangent `w`. This is the exact
metric term plus the radial rank-one term from the tensor test. -/
theorem normal_chain_spherical_radial_test_derivative
    (x : E) (γ : ℝ → E) (v w : E) (t : ℝ) (φ : ℝ → ℝ) (φ' : ℝ)
    (hγ : HasDerivAt γ v t) (hu : ⟪x, γ t⟫_ℝ ∈ Set.Ioo (-1) 1)
    (hw : ⟪γ t, w⟫_ℝ = 0)
    (hφ : HasDerivAt φ φ' (normalChainAngularRadius x (γ t))) :
    let ρ := normalChainAngularRadius x (γ t)
    HasDerivAt (fun s =>
      ⟪φ (normalChainAngularRadius x (γ s)) • normalChainRadialVector x (γ s), w⟫_ℝ)
      (φ ρ * Real.cos ρ * ⟪v, w⟫_ℝ + φ' * Real.sin ρ *
        normalChainAngularDifferential x (γ t) v * normalChainAngularDifferential x (γ t) w) t := by
  let y := γ t
  let ρ := normalChainAngularRadius x y
  let u : ℝ := ⟪x, y⟫_ℝ
  let D := normalChainAngularDifferential x y v
  have hU := radial_inner_derivative x hγ
  have hRad : HasDerivAt (fun s => normalChainRadialVector x (γ s))
      (⟪x, v⟫_ℝ • y + u • v) t := by
    simpa only [normalChainRadialVector, u, y, add_comm] using (hU.fun_smul hγ).sub_const x
  have hφComp : HasDerivAt (fun s => φ (normalChainAngularRadius x (γ s))) (φ' * D) t :=
    hφ.comp t (normal_chain_angular_radius_derivative x γ v t hγ hu)
  have hPair := HasDerivAt.inner ℝ (hφComp.smul hRad) (hasDerivAt_const t w)
  convert hPair using 1
  have hCos : Real.cos ρ = u := Real.cos_arccos hu.1.le hu.2.le
  have hSin : Real.sin ρ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hu.2) (Real.arccos_lt_pi.mpr hu.1)).ne'
  change φ ρ * Real.cos ρ * ⟪v, w⟫_ℝ + φ' * Real.sin ρ * D *
    normalChainAngularDifferential x y w = _
  have hw' : ⟪y, w⟫_ℝ = 0 := hw
  have hDW : normalChainAngularDifferential x y w = -⟪x, w⟫_ℝ / Real.sin ρ := rfl
  rw [hCos, hDW]
  simp only [inner_zero_right, inner_add_left, real_inner_smul_left,
    normalChainRadialVector, inner_sub_left, hw, hw', mul_zero, zero_add, zero_sub]
  field_simp [hSin]
  ring

/-- At a pole the smooth cutoff is constant near the angular value, so the
tensor can still be tested through the metric term even at a radial atom. -/
theorem normal_chain_spherical_radial_test_derivative_of_locally_constant
    (x : E) (γ : ℝ → E) (v w : E) (t : ℝ) (φ : ℝ → ℝ)
    (hγ : HasDerivAt γ v t) (hu : ⟪x, γ t⟫_ℝ ∈ Set.Icc (-1) 1)
    (hw : ⟪γ t, w⟫_ℝ = 0)
    (hφ : φ =ᶠ[𝓝 (normalChainAngularRadius x (γ t))]
      fun _ => φ (normalChainAngularRadius x (γ t))) :
    let ρ := normalChainAngularRadius x (γ t)
    HasDerivAt (fun s =>
      ⟪φ (normalChainAngularRadius x (γ s)) • normalChainRadialVector x (γ s), w⟫_ℝ)
      (φ ρ * Real.cos ρ * ⟪v, w⟫_ℝ) t := by
  let u (s : ℝ) : ℝ := ⟪x, γ s⟫_ℝ
  let ρ (s : ℝ) := normalChainAngularRadius x (γ s)
  have hU : HasDerivAt u ⟪x, v⟫_ℝ t := radial_inner_derivative x hγ
  have hρ : ContinuousAt ρ t := Real.continuous_arccos.continuousAt.comp hU.continuousAt
  have hEq : (fun s =>
      ⟪φ (ρ s) • normalChainRadialVector x (γ s), w⟫_ℝ) =ᶠ[𝓝 t]
      fun s => ⟪φ (ρ t) • normalChainRadialVector x (γ s), w⟫_ℝ := by
    filter_upwards [hφ.comp_tendsto hρ] with s hs
    change φ (ρ s) = φ (ρ t) at hs
    rw [hs]
  have hRad : HasDerivAt (fun s => normalChainRadialVector x (γ s))
      (⟪x, v⟫_ℝ • γ t + u t • v) t := by
    simpa only [normalChainRadialVector, u, add_comm] using (hU.fun_smul hγ).sub_const x
  have hPair0 := HasDerivAt.inner ℝ (hRad.fun_const_smul (φ (ρ t))) (hasDerivAt_const t w)
  have hPair := hPair0.congr_of_eventuallyEq hEq
  convert hPair using 1
  have hCos : Real.cos (ρ t) = u t := Real.cos_arccos hu.1 hu.2
  change φ (ρ t) * Real.cos (ρ t) * ⟪v, w⟫_ℝ = _
  rw [hCos]
  simp [inner_add_left, real_inner_smul_left, hw, mul_assoc]

/-- The test field is globally smooth even with the angular parametrization:
near the poles the radial cutoff is locally constant, leaving the ambient
polynomial radial vector or its constant scalar multiple. -/
theorem normal_chain_spherical_radial_test_smooth (x : E) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ =ᶠ[𝓝 0] fun _ => φ 0) (hπ : φ =ᶠ[𝓝 Real.pi] fun _ => φ Real.pi) :
    ContDiff ℝ ∞ (fun y => φ (normalChainAngularRadius x y) • normalChainRadialVector x y) := by
  have hu : ContDiff ℝ ∞ (fun y : E => ⟪x, y⟫_ℝ) := (innerSL ℝ x).contDiff
  have hRad : ContDiff ℝ ∞ (normalChainRadialVector x) :=
    (hu.smul contDiff_id).sub contDiff_const
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  have hRadiusC : Continuous (normalChainAngularRadius x) :=
    Real.continuous_arccos.comp hu.continuous
  have hCut : ContDiffAt ℝ ∞ (fun y => φ (normalChainAngularRadius x y)) y := by
    by_cases hleft : ⟪x, y⟫_ℝ = -1
    · apply contDiffAt_const.congr_of_eventuallyEq
      have hρ : normalChainAngularRadius x y = Real.pi := by simp [normalChainAngularRadius, hleft]
      exact hπ.comp_tendsto (hρ ▸ hRadiusC.continuousAt)
    by_cases hright : ⟪x, y⟫_ℝ = 1
    · apply contDiffAt_const.congr_of_eventuallyEq
      have hρ : normalChainAngularRadius x y = 0 := by simp [normalChainAngularRadius, hright]
      exact h0.comp_tendsto (hρ ▸ hRadiusC.continuousAt)
    · exact hφ.contDiffAt.comp y ((Real.contDiffAt_arccos hleft hright).comp y hu.contDiffAt)
  exact hCut.smul hRad.contDiffAt

/-- The Fréchet derivative of the ambient radial field paired with a
tangent vector. The angular rank-one term is represented by the actual
unit radial vector of the round sphere. -/
theorem normal_chain_spherical_radial_fderiv_pair (x y v w : E) (φ : ℝ → ℝ) (φ' : ℝ)
    (hu : ⟪x, y⟫_ℝ ∈ Set.Ioo (-1) 1) (hv : ⟪y, v⟫_ℝ = 0) (hw : ⟪y, w⟫_ℝ = 0)
    (hφ : HasDerivAt φ φ' (normalChainAngularRadius x y))
    (hY : DifferentiableAt ℝ (fun z =>
      φ (normalChainAngularRadius x z) • normalChainRadialVector x z) y) :
    let ρ := normalChainAngularRadius x y
    ⟪fderiv ℝ (fun z => φ (normalChainAngularRadius x z) • normalChainRadialVector x z) y v, w⟫_ℝ =
      φ ρ * Real.cos ρ * ⟪v, w⟫_ℝ +
        φ' * Real.sin ρ * ⟪normalChainRadialUnit x y, v⟫_ℝ * ⟪normalChainRadialUnit x y, w⟫_ℝ := by
  let γ (s : ℝ) := y + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h0 : γ 0 = y := by simp [γ]
  have hAt := normal_chain_spherical_radial_test_derivative x γ v w 0 φ φ' hγ
    (h0.symm ▸ hu) (h0.symm ▸ hw) (h0.symm ▸ hφ)
  have hAlong := HasDerivAt.inner ℝ ((h0.symm ▸ hY.hasFDerivAt).comp_hasDerivAt 0 hγ)
    (hasDerivAt_const 0 w)
  simpa only [h0, inner_zero_right, zero_add, normal_chain_angular_differential_as_inner x y v hv,
    normal_chain_angular_differential_as_inner x y w hw] using hAlong.unique hAt

/-- Contracting the metric and rank-one pieces of the radial derivative
with a bilinear tensor gives its orthonormal-basis trace and its radial
directional value. -/
theorem normal_chain_radial_tensor_contraction {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (G : E) (a c : ℝ) :
    (∑ i, C (b i) (a • b i + (c * ⟪b i, G⟫_ℝ) • G)) =
      a * (∑ i, C (b i) (b i)) + c * C G G := by
  have hG : (∑ i, ⟪b i, G⟫_ℝ * C (b i) G) = C G G := by
    have h := congrArg (fun v => C v G) (b.sum_repr' G)
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using h
  simp only [map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, hG]

end YauGap.Spectral
