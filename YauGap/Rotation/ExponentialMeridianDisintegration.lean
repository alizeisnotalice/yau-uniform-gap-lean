module

public import YauGap.Rotation.ExponentialGreenMeridian
public import YauGap.Rotation.ExponentialTangentOrbit
public import YauGap.Rotation.ExponentialRadialProbability

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set NormedSpace Real
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

local notation "S" => sphere (0 : F) 1
local notation "T" y => (ℝ ∙ (y : F))ᗮ
local notation "ST" y => sphere (0 : T y) 1

/-- Unit-speed meridian through a transverse unit direction. -/
def meridianSpherePoint (y : S) (a : ℝ) (w : ST y) : S :=
  ⟨planarArc (y : F) (w : T y) a, mem_sphere_zero_iff_norm.mpr
    (norm_planarArc_eq_one (mem_sphere_zero_iff_norm.mp y.property)
      (mem_sphere_zero_iff_norm.mp w.property)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : T y).property) a)⟩

omit [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
@[simp]
theorem meridianSpherePoint_val (y : S) (a : ℝ) (w : ST y) :
    (meridianSpherePoint y a w : F) = planarArc (y : F) (w : T y) a := rfl

omit [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem continuous_meridianSpherePoint (y : S) :
    Continuous (fun p : ℝ × ST y ↦ meridianSpherePoint y p.1 p.2) := by
  exact (((Real.continuous_cos.comp continuous_fst).smul continuous_const).add
    ((Real.continuous_sin.comp continuous_fst).smul
      ((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_snd))).subtype_mk _

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- Meridians cover every point with its actual angular distance from the pole. -/
theorem exists_meridianSpherePoint_distance (y x : S) {v : F} (hv : ‖v‖ = 1)
    (hyv : ⟪(y : F), v⟫_ℝ = 0) :
    ∃ w : ST y, meridianSpherePoint y (sphericalRotationDistance y x) w = x := by
  obtain ⟨hw, hyw⟩ := sphericalPlaneDirection_unit_tangent y hv hyv x
  let z : T y := ⟨sphericalPlaneDirection y v x,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyw⟩
  let w : ST y := ⟨z, mem_sphere_zero_iff_norm.mpr hw⟩
  refine ⟨w, Subtype.ext ?_⟩
  have he := congrArg Subtype.val (rotationEvaluation_sphericalRotationRepresentative y hv hyv x)
  rw [sphericalRotationRepresentative_eq_planeRotation] at he
  change exp (sphericalRotationDistance y x • planarGenerator (y : F)
    (sphericalPlaneDirection y v x)) (y : F) = (x : F) at he
  rw [exp_planarGenerator_apply_base (mem_sphere_zero_iff_norm.mp y.property) hw hyw] at he
  exact he

private def poleSphereAction (y : S) (U : orthogonalStabilizer (y : F)) (x : S) : S :=
  sphereIsometryMap (Unitary.linearIsometryEquiv U.1) x

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_poleSphereAction (y : S) :
    Continuous (fun p : orthogonalStabilizer (y : F) × S ↦ poleSphereAction y p.1 p.2) :=
  ((((isometry_stabilizerValue (y : F)).continuous.comp continuous_fst).clm_apply
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem meridianSpherePoint_equivariant (y : S) (U : orthogonalStabilizer (y : F))
    (a : ℝ) (w : ST y) :
    poleSphereAction y U (meridianSpherePoint y a w) =
      meridianSpherePoint y a (tangentStabilizerAction (y : F) U w) := by
  apply Subtype.ext
  change stabilizerValue (y : F) U (planarArc (y : F) (w : T y) a) =
    planarArc (y : F) (tangentStabilizerAction (y : F) U w : T y) a
  simp [planarArc, show stabilizerValue (y : F) U y = y from U.property]

/-- Spherical probability disintegrates into transverse sphere probability and the
exact radial probability density, for arbitrary measurable functions. -/
theorem lintegral_sphericalProbability_meridian [Nontrivial F]
    (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : S) {v : F}
    (hv : ‖v‖ = 1) (hyv : ⟪(y : F), v⟫_ℝ = 0)
    {ν : Measure (orthogonalStabilizer (y : F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂sphericalProbability F) =
      ENNReal.ofReal (sphericalRadialAreaRatio F n) *
        ∫⁻ a in Ioo 0 π, ENNReal.ofReal (Real.sin a ^ n) *
          ∫⁻ w : ST y, f (meridianSpherePoint y a w) ∂sphericalProbability (T y) := by
  let z : T y := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyv⟩
  have : Nontrivial (T y) := ⟨⟨z, 0, by
    intro hz
    have hn := congrArg norm hz
    change ‖v‖ = ‖(0 : T y)‖ at hn
    simp [hv] at hn⟩⟩
  let m : ℝ → ℝ≥0∞ := fun a ↦ ∫⁻ w : ST y, f (meridianSpherePoint y a w)
    ∂sphericalProbability (T y)
  have hm : Measurable m :=
    (hf.comp (continuous_meridianSpherePoint y).measurable).lintegral_prod_right'
  have hOrb (x : S) :
      (∫⁻ U, f (poleSphereAction y U x) ∂ν) = m (sphericalRotationDistance y x) := by
    obtain ⟨w, hw⟩ := exists_meridianSpherePoint_distance y x hv hyv
    let a := sphericalRotationDistance y x
    have hM : Measurable (fun q : ST y ↦ f (meridianSpherePoint y a q)) :=
      hf.comp (((continuous_meridianSpherePoint y).comp (continuous_const.prodMk continuous_id)).measurable)
    have hE : Measurable (fun U : orthogonalStabilizer (y : F) ↦ tangentStabilizerAction (y : F) U w) :=
      ((continuous_tangentStabilizerAction (y : F)).comp (continuous_id.prodMk continuous_const)).measurable
    calc
      _ = ∫⁻ U, f (meridianSpherePoint y a (tangentStabilizerAction (y : F) U w)) ∂ν :=
        lintegral_congr fun U ↦ congrArg f
          ((congrArg (poleSphereAction y U) hw).symm.trans (meridianSpherePoint_equivariant y U a w))
      _ = _ := by
        rw [← lintegral_map hM hE, tangentStabilizer_haar_pushforward]
  have hF (U : orthogonalStabilizer (y : F)) :
      (∫⁻ x, f (poleSphereAction y U x) ∂sphericalProbability F) =
        ∫⁻ x, f x ∂sphericalProbability F :=
    (measurePreserving_sphereIsometryMap_probability (Unitary.linearIsometryEquiv U.1)).lintegral_comp hf
  have hM : Measurable (fun p : orthogonalStabilizer (y : F) × S ↦ f (poleSphereAction y p.1 p.2)) :=
    hf.comp (continuous_poleSphereAction y).measurable
  calc
    _ = ∫⁻ U, (∫⁻ x, f (poleSphereAction y U x) ∂sphericalProbability F) ∂ν := by
      simp only [hF, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, (∫⁻ U, f (poleSphereAction y U x) ∂ν) ∂sphericalProbability F :=
      lintegral_lintegral_swap hM.aemeasurable
    _ = ∫⁻ x, m (sphericalRotationDistance y x) ∂sphericalProbability F := lintegral_congr hOrb
    _ = _ := lintegral_sphericalProbability_angle n b y hm

/-- Angular probability measure with its spherical volume weight and support. -/
def meridianRadiusProbability (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo 0 π)).withDensity fun a ↦
    ENNReal.ofReal (sphericalRadialAreaRatio F n) * ENNReal.ofReal (Real.sin a ^ n)

/-- Genuine measure-preserving spherical meridian coordinates, including
the full transverse sphere and both poles as zero-measure exceptions. -/
theorem measurePreserving_meridianSpherePoint [Nontrivial F]
    (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : S) {v : F}
    (hv : ‖v‖ = 1) (hyv : ⟪(y : F), v⟫_ℝ = 0)
    {ν : Measure (orthogonalStabilizer (y : F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : ℝ × ST y ↦ meridianSpherePoint y p.1 p.2)
      ((meridianRadiusProbability F n).prod (sphericalProbability (T y))) (sphericalProbability F) := by
  let z : T y := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyv⟩
  have : Nontrivial (T y) := ⟨⟨z, 0, by
    intro hz
    have hn := congrArg norm hz
    change ‖v‖ = ‖(0 : T y)‖ at hn
    simp [hv] at hn⟩⟩
  let P := fun p : ℝ × ST y ↦ meridianSpherePoint y p.1 p.2
  have hP : Measurable P := (continuous_meridianSpherePoint y).measurable
  let c := ENNReal.ofReal (sphericalRadialAreaRatio F n)
  have hs : Measurable (fun a : ℝ ↦ ENNReal.ofReal (Real.sin a ^ n)) :=
    (Real.continuous_sin.pow n).measurable.ennreal_ofReal
  have hd : Measurable (fun a : ℝ ↦ c * ENNReal.ofReal (Real.sin a ^ n)) := hs.const_mul c
  refine ⟨hP, ?_⟩
  ext s hsm
  let f : S → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hsm
  have hfm : Measurable (fun p : ℝ × ST y ↦ f (P p)) := hf.comp hP
  have hm : Measurable (fun a ↦ ∫⁻ w : ST y, f (P (a, w)) ∂sphericalProbability (T y)) :=
    hfm.lintegral_prod_right'
  rw [Measure.map_apply hP hsm]
  calc
    _ = ∫⁻ p : ℝ × ST y, f (P p) ∂((meridianRadiusProbability F n).prod
        (sphericalProbability (T y))) := by
      change _ = ∫⁻ p : ℝ × ST y, (P ⁻¹' s).indicator 1 p ∂_
      exact (lintegral_indicator_one (hP hsm)).symm
    _ = ∫⁻ a, (∫⁻ w : ST y, f (P (a, w)) ∂sphericalProbability (T y))
        ∂meridianRadiusProbability F n := lintegral_prod _ hfm.aemeasurable
    _ = c * ∫⁻ a in Ioo 0 π, ENNReal.ofReal (Real.sin a ^ n) *
          ∫⁻ w : ST y, f (P (a, w)) ∂sphericalProbability (T y) := by
      unfold meridianRadiusProbability
      rw [lintegral_withDensity_eq_lintegral_mul _ hd hm]
      refine (lintegral_congr (fun a ↦ ?_)).trans (lintegral_const_mul c (hs.mul hm))
      exact mul_assoc _ _ _
    _ = ∫⁻ x, f x ∂sphericalProbability F :=
      (lintegral_sphericalProbability_meridian n b y hv hyv (ν := ν) hf).symm
    _ = _ := lintegral_indicator_one hsm

end

end YauGap.Rotation
