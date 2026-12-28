module

public import YauGap.Rotation.ExponentialPolarSector
public import YauGap.Rotation.ExponentialRadialCone
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Real Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The unit vector along the first factor of the orthogonal real product. -/
def axialNorthPole : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, 0)

local notation "H" => WithLp 2 (ℝ × E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem axialNorthPole_inner (z : ℝ × E) :
    ⟪axialNorthPole E, WithLp.toLp 2 z⟫_ℝ = z.1 := by
  simp [axialNorthPole, RCLike.inner_apply]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem axialProduct_norm_sq (z : ℝ × E) :
    ‖(WithLp.toLp 2 z : H)‖ ^ 2 = z.1 ^ 2 + ‖z.2‖ ^ 2 := by
  simp [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

/-- Exact integration of a radial function on the Euclidean unit cone at the
orthogonal product pole. Its volume constant is the transverse sphere area. -/
theorem lintegral_axialUnitBall_angle (n : ℕ) (hn : Module.finrank ℝ E = n + 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in ball (0 : H) 1, f (Real.arccos (⟪axialNorthPole E, z⟫_ℝ / ‖z‖))) =
      (volume : Measure E).toSphere univ * ENNReal.ofReal (1 / ((n : ℝ) + 2)) *
        ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (Real.sin θ ^ n) * f θ := by
  let b : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 ^ 2 + p.2 ^ 2 < 1 then
    f (Real.arccos (p.1 / √(p.1 ^ 2 + p.2 ^ 2))) else 0
  let g : H → ℝ≥0∞ := fun z ↦ f (Real.arccos (⟪axialNorthPole E, z⟫_ℝ / ‖z‖))
  have hm : Measurable b := by
    apply Measurable.ite
    · exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
        continuous_const).measurableSet
    · exact hf.comp (Real.continuous_arccos.measurable.comp
        (measurable_fst.div ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable))
    · exact measurable_const
  have hg : Measurable g := hf.comp (Real.continuous_arccos.measurable.comp
    ((continuous_const.inner continuous_id).measurable.div continuous_norm.measurable))
  have h₁ : (∫⁻ z in ball (0 : H) 1, g z) = ∫⁻ p : ℝ × E, b (p.1, ‖p.2‖) := by
    rw [← lintegral_indicator measurableSet_ball, ← (WithLp.volume_preserving_toLp ℝ E).lintegral_comp
      (hg.indicator measurableSet_ball)]
    apply lintegral_congr
    intro p
    have hnorm : ‖(WithLp.toLp 2 p : H)‖ = √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
      rw [← axialProduct_norm_sq E p, Real.sqrt_sq (norm_nonneg _)]
    have hB : (WithLp.toLp 2 p : H) ∈ ball 0 1 ↔ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 := by
      rw [mem_ball, dist_zero_right, ← axialProduct_norm_sq E p]
      simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg (WithLp.toLp 2 p : H))
        (zero_le_one : (0 : ℝ) ≤ 1)).symm
    by_cases h : p.1 ^ 2 + ‖p.2‖ ^ 2 < 1
    · rw [indicator_of_mem (hB.mpr h)]
      unfold g
      rw [axialNorthPole_inner E p, hnorm]
      simp [b, h]
    · rw [indicator_of_notMem (hB.not.mpr h)]
      simp [b, h]
  rw [show (fun z : H ↦ f (Real.arccos (⟪axialNorthPole E, z⟫_ℝ / ‖z‖))) = g from rfl, h₁]
  have hm' : Measurable (fun p : ℝ × E ↦ b (p.1, ‖p.2‖)) :=
    hm.comp (measurable_fst.prodMk (continuous_norm.measurable.comp measurable_snd))
  have hWR (a : ℝ) : (∫⁻ z : E, b (a, ‖z‖)) =
      (volume : Measure E).toSphere univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * b (a, r) :=
    lintegral_norm_eq_radial E n hn (f := fun r ↦ b (a, r))
      (hm.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ p : ℝ × E, b (p.1, ‖p.2‖) ∂(volume : Measure ℝ).prod (volume : Measure E)) = _
  rw [lintegral_prod _ hm'.aemeasurable]
  change (∫⁻ a : ℝ, ∫⁻ z : E, b (a, ‖z‖)) = _
  simp_rw [hWR]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _)]
  let q : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.2 ^ n) * b p
  have hq : Measurable q := ((continuous_snd.pow _).measurable.ennreal_ofReal).mul hm
  have hR :
      (∫⁻ a : ℝ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * b (a, r)) =
        ∫⁻ p in upperRadialDisk,
          ENNReal.ofReal (p.2 ^ n) * f (Real.arccos (p.1 / √(p.1 ^ 2 + p.2 ^ 2))) := by
    rw [← setLIntegral_univ, ← setLIntegral_prod q hq.aemeasurable]
    let S : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
    have hS : MeasurableSet S := (isOpen_lt
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
    have he : q = S.indicator
        (fun p ↦ ENNReal.ofReal (p.2 ^ n) * f (Real.arccos (p.1 / √(p.1 ^ 2 + p.2 ^ 2)))) := by
      funext p
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp]
        change ENNReal.ofReal (p.2 ^ n) * (if p ∈ S then _ else 0) = _
        rw [ite_eq_left hp]
      · rw [indicator_of_notMem hp]
        change ENNReal.ofReal (p.2 ^ n) * (if p ∈ S then _ else 0) = _
        rw [ite_eq_right hp, mul_zero]
    rw [he, lintegral_indicator hS, Measure.restrict_restrict hS]
    congr 2
    ext p
    simp [S, upperRadialDisk, and_comm]
  rw [hR, lintegral_upperRadialDisk_angle n hf, mul_assoc]

/-- Area of the unit transverse sphere in dimension `n + 1`. -/
def transverseSphereArea (n : ℕ) : ℝ≥0∞ :=
  (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere univ

/-- For an arbitrary pole on a round sphere, the exact radial area element is
the area of the transverse sphere times `sin(l)^n dl`. -/
theorem lintegral_toSphere_angle (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ E)
    {y : E} (hy : ‖y‖ = 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : sphere (0 : E) 1, f (Real.arccos ⟪y, (x : E)⟫_ℝ) ∂(volume : Measure E).toSphere) =
      transverseSphereArea n * ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (Real.sin θ ^ n) * f θ := by
  let W := EuclideanSpace ℝ (Fin (n + 1))
  let F := WithLp 2 (ℝ × W)
  have hW : Module.finrank ℝ W = n + 1 := by simp [W]
  have hF : Module.finrank ℝ F = n + 2 := by
    change Module.finrank ℝ (WithLp 2 (ℝ × W)) = _
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × W)).finrank_eq, Module.finrank_prod, Module.finrank_self, hW]
    omega
  have hE : Module.finrank ℝ E = n + 2 := by
    rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hNorth : ‖axialNorthPole W‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1), axialNorthPole,
      axialProduct_norm_sq W]
    simp
  let bF := (stdOrthonormalBasis ℝ F).reindex (finCongr hF)
  let q := b.repr.trans bF.repr.symm
  let D := (ℝ ∙ (q y - axialNorthPole W))ᗮ
  let e := q.trans D.reflection
  have he : e y = axialNorthPole W := Submodule.reflection_sub (by rw [q.norm_map, hy, hNorth])
  have hChange :
      (∫⁻ z in ball (0 : E) 1, f (Real.arccos (⟪y, z⟫_ℝ / ‖z‖))) =
      ∫⁻ z in ball (0 : F) 1, f (Real.arccos (⟪axialNorthPole W, z⟫_ℝ / ‖z‖)) := by
    let g : F → ℝ≥0∞ := fun z ↦ f (Real.arccos (⟪axialNorthPole W, z⟫_ℝ / ‖z‖))
    have hg : Measurable g := hf.comp (Real.continuous_arccos.measurable.comp
      ((continuous_const.inner continuous_id).measurable.div continuous_norm.measurable))
    change (∫⁻ z in ball (0 : E) 1, _) = ∫⁻ z in ball (0 : F) 1, g z
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← e.measurePreserving.lintegral_comp (hg.indicator measurableSet_ball)]
    apply lintegral_congr
    intro z
    have hBall : e z ∈ ball 0 1 ↔ z ∈ ball 0 1 := by
      simp only [mem_ball, dist_zero_right, e.norm_map]
    by_cases hz : z ∈ ball 0 1
    · rw [indicator_of_mem hz, indicator_of_mem (hBall.mpr hz)]
      unfold g
      rw [← he, e.inner_map_map, e.norm_map]
    · rw [indicator_of_notMem hz, indicator_of_notMem (hBall.not.mpr hz)]
  let c := ENNReal.ofReal (1 / ((n : ℝ) + 2))
  have hcn : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := (lintegral_unitBall_angle_eq_toSphere E n hE y hf).symm.trans
    (hChange.trans (lintegral_axialUnitBall_angle W n hW hf))
  change c * _ = transverseSphereArea n * c * _ at h
  rw [mul_comm (transverseSphereArea n) c, mul_assoc] at h
  have h' := congrArg (fun z ↦ c⁻¹ * z) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hcn hcTop, one_mul] using h'

end

end YauGap.Rotation
