module

public import YauGap.Harmonic.SpherePoincare

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Harmonic

variable {n : ℕ} {D : Set (E (n + 2))}

abbrev sideMeasure (D : Set (E (n + 2))) : Measure (E (n + 2)) := (sphereVolume n).restrict D

theorem finite_sideMeasure (D : Set (E (n + 2))) : IsFiniteMeasure (sideMeasure D) := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  infer_instance

/-- An ambient smooth test may have support away from the sphere. Its support on the
sphere must lie inside the chosen side. -/
def sideSupported (D : Set (E (n + 2))) (f : E (n + 2) → ℝ) : Prop :=
  tsupport f ∩ unitSphere n ⊆ D

theorem roundGradient_sub_const {f : E (n + 2) → ℝ} (hf : Differentiable ℝ f) (c : ℝ)
    (x : E (n + 2)) : Geometry.roundGradient (fun y => f y - c) x = Geometry.roundGradient f x := by
  have hd : fderiv ℝ (fun y => f y - c) x = fderiv ℝ f x := by
    have h := (((hf x).hasFDerivAt).sub (hasFDerivAt_const c x)).fderiv
    change fderiv ℝ (fun y => f y - c) x = _ at h
    simpa only [sub_zero] using h
  simp only [Geometry.roundGradient, gradient, hd]

theorem roundGradient_eq_zero_of_notMem_tsupport {f : E (n + 2) → ℝ} {x : E (n + 2)}
    (hx : x ∉ tsupport f) : Geometry.roundGradient f x = 0 := by
  have heq := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd : fderiv ℝ f x = 0 := by
    rw [heq.fderiv_eq]
    exact fderiv_const_apply (𝕜 := ℝ) (x := x) 0
  simp [Geometry.roundGradient, Geometry.roundProjection, gradient, hd]

/-- A nonempty spherical open set disjoint from the side anchors the Dirichlet Poincaré
inequality there. The bound holds for all smooth tests supported in that side. -/
theorem side_dirichlet_poincare (hD : MeasurableSet D)
    {O : Set (E (n + 2))} (hO : IsOpen O) (hO' : (unitSphere n ∩ O).Nonempty)
    (hDO : Disjoint (unitSphere n ∩ O) D) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f → sideSupported D f →
      (∫ x, f x ^ 2 ∂sideMeasure D) ≤ C * ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sideMeasure D := by
  let μ := sphereVolume n
  let : IsFiniteMeasure μ := finite_sphereVolume n
  obtain ⟨z, hzS, hzO⟩ := hO'
  have hμO : 0 < μ.real O := ENNReal.toReal_pos
    (sphereVolume_pos_of_mem_open hO hzS hzO).ne' (measure_ne_top _ _)
  have hμ : 0 < μ.real univ := ENNReal.toReal_pos
    (sphereVolume_pos_of_mem_open isOpen_univ hzS (mem_univ z)).ne' (measure_ne_top _ _)
  have hAE : ∀ᵐ x ∂μ, x ∈ unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  obtain ⟨A, hA, hP⟩ := sphere_poincare n
  refine ⟨(1 + μ.real univ / μ.real O) * A, mul_pos (by positivity) hA, fun f hf hs => ?_⟩
  let c := Poincare.center μ univ f
  let e := ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂μ
  have hi : Integrable f μ := integrable_sphereVolume_of_continuous hf.continuous
  have hi₂ : Integrable (fun x => f x ^ 2) μ := integrable_sphereVolume_of_continuous (hf.continuous.pow 2)
  have havg : (∫ x, (f x - c) ∂μ) = 0 := by
    have hcenter := Poincare.center_mul hμ f
    rw [setIntegral_univ] at hcenter
    rw [integral_sub hi (integrable_const c), integral_const, smul_eq_mul, ← hcenter, mul_comm, sub_self]
  have hvariance : Poincare.errorSq μ univ f c ≤ A * e := by
    have h := hP (fun x => f x - c) (hf.sub contDiff_const) havg
    simpa only [Poincare.errorSq, setIntegral_univ, e, roundGradient_sub_const (hf.differentiable (by simp))]
      using h
  have hOvar : Poincare.errorSq μ O f c = μ.real O * c ^ 2 := by
    unfold Poincare.errorSq
    have hS_O : ∀ᵐ x ∂μ.restrict O, x ∈ unitSphere n :=
      hAE.filter_mono (ae_mono Measure.restrict_le_self)
    calc
      _ = ∫ x in O, c ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hS_O, ae_restrict_mem hO.measurableSet] with x hxS hxO
        have hx : x ∉ tsupport f := fun h => Set.disjoint_left.mp hDO ⟨hxS, hxO⟩ (hs ⟨h, hxS⟩)
        rw [image_eq_zero_of_notMem_tsupport hx, zero_sub, neg_sq]
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have hc : c ^ 2 ≤ (A * e) / μ.real O := by
    apply (le_div_iff₀ hμO).2
    rw [mul_comm, ← hOvar]
    exact (Poincare.errorSq_mono hi hi₂ (subset_univ O) c).trans hvariance
  have hMass : (∫ x, f x ^ 2 ∂μ) = Poincare.errorSq μ univ f c + μ.real univ * c ^ 2 := by
    simpa only [c, Poincare.errorSq, setIntegral_univ, sub_zero] using
      (Poincare.errorSq_center_add hi hi₂ hμ (0 : ℝ)).symm
  have hSideE : (∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sideMeasure D) = e := by
    rw [← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [hAE] with x hxS
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD]
    · have hz : x ∉ tsupport f := fun h => hxD (hs ⟨h, hxS⟩)
      rw [indicator_of_notMem hxD, roundGradient_eq_zero_of_notMem_tsupport hz, norm_zero, zero_pow (by decide)]
  have hMassSide : (∫ x, f x ^ 2 ∂sideMeasure D) ≤ ∫ x, f x ^ 2 ∂μ :=
    setIntegral_le_integral hi₂ (Eventually.of_forall fun _ => sq_nonneg _)
  rw [hSideE]
  calc
    _ ≤ ∫ x, f x ^ 2 ∂μ := hMassSide
    _ = _ := hMass
    _ ≤ A * e + μ.real univ * ((A * e) / μ.real O) :=
      add_le_add hvariance (mul_le_mul_of_nonneg_left hc hμ.le)
    _ = _ := by ring

end YauGap.Harmonic
