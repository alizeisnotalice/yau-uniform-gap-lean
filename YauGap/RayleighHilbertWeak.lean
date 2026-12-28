module

public import YauGap.RayleighHilbertMinimizing

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))}

/-- A normalized weak Rayleigh pair at the smooth Rayleigh infimum.
The scalar component has zero mean and the vector component gives its energy and weak equation. -/
structure IsWeakRayleighPair (hM : Hypersurface M)
    (u : Lp ℝ 2 (surfaceMeasure M)) (v : Lp (E (n + 2)) 2 (surfaceMeasure M)) : Prop where
  mean_zero : ⟪u, surfaceOneL2 hM⟫_ℝ = 0
  mass_one : ‖u‖ ^ 2 = 1
  energy_minimum : ‖v‖ ^ 2 = firstRayleighValue M
  weak_equation (g : E (n + 2) → ℝ) (hg : ContDiff ℝ ∞ g) :
    ⟪v, surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ =
      firstRayleighValue M * ⟪u, surfaceL2 hM g hg.continuous⟫_ℝ

private theorem hilbert_quadratic_linear_eq_zero {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ (2 * a) * t + b * t ^ 2) : a = 0 := by
  let p (t : ℝ) := (2 * a) * t + b * t ^ 2
  have hmin : IsLocalMin p 0 := Eventually.of_forall fun t => by simpa [p] using h t
  have hd : HasDerivAt p (2 * a) 0 := by
    have hpoly := (((hasDerivAt_id' (x := (0 : ℝ))).const_mul (2 * a)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul b))
    change HasDerivAt p _ 0 at hpoly
    simpa using hpoly
  have hzero := hmin.hasDerivAt_eq_zero hd
  linarith

set_option maxHeartbeats 750000 in
private theorem limit_perturbation_lower_bound (hM : Hypersurface M) (s : RayleighMinSequence M)
    {u : Lp ℝ 2 (surfaceMeasure M)} {v : Lp (E (n + 2)) 2 (surfaceMeasure M)}
    (hu : Tendsto (s.valuesL2 hM) atTop (𝓝 u))
    (hv : Tendsto (s.gradientsL2 hM) atTop (𝓝 v))
    {g : E (n + 2) → ℝ} (hg : ContDiff ℝ ∞ g) (hmean : (∫ x, g x ∂surfaceMeasure M) = 0)
    (t : ℝ) :
    firstRayleighValue M * ‖u + t • surfaceL2 hM g hg.continuous‖ ^ 2 ≤
      ‖v + t • surfaceGradientL2 hM g (hg.of_le (by simp))‖ ^ 2 := by
  let G := surfaceL2 hM g hg.continuous
  let DG := surfaceGradientL2 hM g (hg.of_le (by simp))
  have hU : Tendsto (fun j => s.valuesL2 hM j + t • G) atTop (𝓝 (u + t • G)) :=
    hu.add tendsto_const_nhds
  have hV : Tendsto (fun j => s.gradientsL2 hM j + t • DG) atTop (𝓝 (v + t • DG)) :=
    hv.add tendsto_const_nhds
  apply le_of_tendsto_of_tendsto ((hU.norm.pow 2).const_mul (firstRayleighValue M)) (hV.norm.pow 2)
  apply Eventually.of_forall
  intro j
  change firstRayleighValue M * ‖s.valuesL2 hM j + t • G‖ ^ 2 ≤
    ‖s.gradientsL2 hM j + t • DG‖ ^ 2
  let f := s.toFun j
  have hf : ContDiff ℝ ∞ f := s.smooth j
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  let w (x : E (n + 2)) := f x + t * g x
  have hw : ContDiff ℝ ∞ w := hf.add (contDiff_const.mul hg)
  have hw₀ : (∫ x, w x ∂surfaceMeasure M) = 0 := by
    change (∫ x, f x + t * g x ∂surfaceMeasure M) = 0
    rw [integral_add (integrable_surface_of_continuous hM hf.continuous)
      ((integrable_surface_of_continuous hM hg.continuous).const_mul t), integral_const_mul,
      hmean, mul_zero, add_zero]
    exact s.mean_zero j
  have hwval : surfaceL2 hM w hw.continuous = s.valuesL2 hM j + t • G := by
    calc
      _ = surfaceL2 hM f hf.continuous +
          surfaceL2 hM (fun x => t * g x) (continuous_const.mul hg.continuous) :=
        surfaceL2_add hM hf.continuous (continuous_const.mul hg.continuous)
      _ = _ := by rw [surfaceL2_mul hM hg.continuous]; rfl
  have hwgrad : surfaceGradientL2 hM w (hw.of_le (by simp)) = s.gradientsL2 hM j + t • DG := by
    calc
      _ = surfaceGradientL2 hM f hf₁ + surfaceGradientL2 hM (fun x => t * g x) (contDiff_const.mul hg₁) :=
        surfaceGradientL2_add hM hf₁ (contDiff_const.mul hg₁)
      _ = _ := by rw [surfaceGradientL2_mul hM hg₁]; rfl
  rw [← hwval, ← hwgrad, surfaceL2_norm_sq, surfaceGradientL2_norm_sq]
  exact firstRayleighValue_mul_surfaceMass_le hw hw₀

private theorem weak_equation_mean_zero_of_tendsto (hM : Hypersurface M) (s : RayleighMinSequence M)
    {u : Lp ℝ 2 (surfaceMeasure M)} {v : Lp (E (n + 2)) 2 (surfaceMeasure M)}
    (hu : Tendsto (s.valuesL2 hM) atTop (𝓝 u))
    (hv : Tendsto (s.gradientsL2 hM) atTop (𝓝 v))
    (hu₂ : ‖u‖ ^ 2 = 1) (hv₂ : ‖v‖ ^ 2 = firstRayleighValue M)
    {g : E (n + 2) → ℝ} (hg : ContDiff ℝ ∞ g) (hmean : (∫ x, g x ∂surfaceMeasure M) = 0) :
    ⟪v, surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ =
      firstRayleighValue M * ⟪u, surfaceL2 hM g hg.continuous⟫_ℝ := by
  let G := surfaceL2 hM g hg.continuous
  let DG := surfaceGradientL2 hM g (hg.of_le (by simp))
  have hpoly (t : ℝ) :
      0 ≤ (2 * (⟪v, DG⟫_ℝ - firstRayleighValue M * ⟪u, G⟫_ℝ)) * t +
        (‖DG‖ ^ 2 - firstRayleighValue M * ‖G‖ ^ 2) * t ^ 2 := by
    have ht : firstRayleighValue M * ‖u + t • G‖ ^ 2 ≤ ‖v + t • DG‖ ^ 2 :=
      limit_perturbation_lower_bound hM s hu hv hg hmean t
    simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hu₂, hv₂] at ht
    linarith only [ht]
  exact sub_eq_zero.mp (hilbert_quadratic_linear_eq_zero hpoly)

/-- A strong (L^2) limit of scalar and gradient representatives of a normalized
minimizing sequence is a normalized weak Rayleigh pair. -/
theorem isWeakRayleighPair_of_tendsto (hM : Hypersurface M) (s : RayleighMinSequence M)
    {u : Lp ℝ 2 (surfaceMeasure M)} {v : Lp (E (n + 2)) 2 (surfaceMeasure M)}
    (hu : Tendsto (s.valuesL2 hM) atTop (𝓝 u))
    (hv : Tendsto (s.gradientsL2 hM) atTop (𝓝 v)) : IsWeakRayleighPair hM u v := by
  have huMass : Tendsto (fun j => ‖s.valuesL2 hM j‖ ^ 2) atTop (𝓝 (1 : ℝ)) := by
    simpa only [s.valuesL2_norm_sq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hu₂ := tendsto_nhds_unique (hu.norm.pow 2) huMass
  have hvEnergy : Tendsto (fun j => ‖s.gradientsL2 hM j‖ ^ 2) atTop
      (𝓝 (firstRayleighValue M)) := by
    simpa only [s.gradientsL2_norm_sq] using s.energy_tendsto
  have hv₂ := tendsto_nhds_unique (hv.norm.pow 2) hvEnergy
  have huMean : Tendsto (fun j => ⟪s.valuesL2 hM j, surfaceOneL2 hM⟫_ℝ) atTop (𝓝 0) := by
    simpa only [s.inner_valuesL2_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have huMean' : Tendsto (fun j => ⟪s.valuesL2 hM j, surfaceOneL2 hM⟫_ℝ) atTop
      (𝓝 ⟪u, surfaceOneL2 hM⟫_ℝ) := hu.inner tendsto_const_nhds
  have hu₀ := tendsto_nhds_unique huMean' huMean
  refine ⟨hu₀, hu₂, hv₂, ?_⟩
  intro g hg
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let c := (∫ x, g x ∂surfaceMeasure M) / (surfaceMeasure M).real univ
  let g₀ (x : E (n + 2)) := g x - c
  have hg₀ : ContDiff ℝ ∞ g₀ := hg.sub contDiff_const
  have hden : 0 < (surfaceMeasure M).real univ :=
    ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  have hgMean : (∫ x, g₀ x ∂surfaceMeasure M) = 0 := by
    change (∫ x, g x - c ∂surfaceMeasure M) = 0
    rw [integral_sub (integrable_surface_of_continuous hM hg.continuous) (integrable_const c),
      integral_const, smul_eq_mul]
    dsimp only [c]
    field_simp
    ring
  have hgLin : surfaceL2 hM g₀ hg₀.continuous = surfaceL2 hM g hg.continuous - c • surfaceOneL2 hM := by
    have hconst : surfaceL2 hM (fun _ => c) continuous_const = c • surfaceOneL2 hM := by
      simpa only [mul_one, surfaceOneL2] using
        surfaceL2_mul hM (f := fun _ => 1) continuous_const c
    exact (surfaceL2_sub hM hg.continuous (f := g) (g := fun _ => c) continuous_const).trans
      (congrArg (fun h => surfaceL2 hM g hg.continuous - h) hconst)
  have hgGrad : surfaceGradientL2 hM g₀ (hg₀.of_le (by simp)) =
      surfaceGradientL2 hM g (hg.of_le (by simp)) := by
    apply Lp.ext
    filter_upwards [surfaceGradientL2_ae hM g₀ (hg₀.of_le (by simp)),
      surfaceGradientL2_ae hM g (hg.of_le (by simp))] with x hx hy
    exact hx.trans ((surfaceGradient_sub_const (M := M) g c x).trans hy.symm)
  have hw := weak_equation_mean_zero_of_tendsto hM s hu hv hu₂ hv₂ hg₀ hgMean
  rwa [hgGrad, hgLin, inner_sub_right, real_inner_smul_right, hu₀, mul_zero, sub_zero] at hw

/-- Strong convergence of the scalar representatives already produces a strong gradient
limit and the weak eigenvalue equation for the resulting pair. -/
theorem exists_weakRayleighPair_of_values_tendsto (hM : Hypersurface M) (s : RayleighMinSequence M)
    {u : Lp ℝ 2 (surfaceMeasure M)} (hu : Tendsto (s.valuesL2 hM) atTop (𝓝 u)) :
    ∃ v : Lp (E (n + 2)) 2 (surfaceMeasure M),
      Tendsto (s.gradientsL2 hM) atTop (𝓝 v) ∧ IsWeakRayleighPair hM u v := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (s.cauchySeq_gradientsL2 hM hu.cauchySeq)
  exact ⟨v, hv, isWeakRayleighPair_of_tendsto hM s hu hv⟩

end YauGap
