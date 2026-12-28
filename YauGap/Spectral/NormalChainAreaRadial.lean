module

public import YauGap.Spectral.BesselTraceContraction
public import YauGap.Sampling.LocalRadialStationarity
public import YauGap.Hodge.TraceGradient

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Sampling YauGap.Hodge

namespace YauGap.Spectral

set_option maxHeartbeats 800000

variable {n : ℕ} {M : Set (E (n+2))}

noncomputable def normalChainAngularScalar (b : ℝ → ℝ) (z : ℝ) : ℝ :=
  normalChainRadialCutoff b (Real.arccos z)

theorem normal_chain_angular_scalar_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ Ioo 0 (Real.pi/2)) :
    ContDiff ℝ ∞ (normalChainAngularScalar b) := by
  obtain ⟨hCut,h0,hπ⟩ := normal_chain_radial_cutoff_smooth hb hs
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 1
  · subst z
    apply contDiffAt_const.congr_of_eventuallyEq
    exact h0.comp_tendsto (by simpa only [Real.arccos_one] using Real.continuous_arccos.continuousAt.tendsto (x := (1:ℝ)))
  by_cases hz' : z = -1
  · subst z
    apply contDiffAt_const.congr_of_eventuallyEq
    exact hπ.comp_tendsto (by simpa only [Real.arccos_neg_one] using Real.continuous_arccos.continuousAt.tendsto (x := (-1:ℝ)))
  exact hCut.contDiffAt.comp z (Real.contDiffAt_arccos hz' hz)

theorem normal_chain_angular_scalar_derivative {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ Ioo 0 (Real.pi/2)) (z : ℝ) :
    deriv (normalChainAngularScalar b) z = b (Real.arccos z) / Real.sin (Real.arccos z) := by
  obtain ⟨_,h0,hπ⟩ := normal_chain_radial_cutoff_smooth hb hs
  by_cases hz : z = 1
  · subst z
    have h := h0.comp_tendsto (by simpa only [Real.arccos_one] using Real.continuous_arccos.continuousAt.tendsto (x := (1:ℝ)))
    have hd := (hasDerivAt_const (1:ℝ) (normalChainRadialCutoff b 0)).congr_of_eventuallyEq h
    change HasDerivAt (normalChainAngularScalar b) 0 1 at hd
    rw [hd.deriv,Real.arccos_one,Real.sin_zero,div_zero]
  by_cases hz' : z = -1
  · subst z
    have h := hπ.comp_tendsto (by simpa only [Real.arccos_neg_one] using Real.continuous_arccos.continuousAt.tendsto (x := (-1:ℝ)))
    have hd := (hasDerivAt_const (-1:ℝ) (normalChainRadialCutoff b Real.pi)).congr_of_eventuallyEq h
    change HasDerivAt (normalChainAngularScalar b) 0 (-1) at hd
    rw [hd.deriv,Real.arccos_neg_one,Real.sin_pi,div_zero]
  have h := (normal_chain_radial_cutoff_derivative hb.continuous ((subset_tsupport b).trans hs)
    (Real.arccos z)).comp z (Real.hasDerivAt_arccos hz' hz)
  change HasDerivAt (normalChainAngularScalar b)
    (-b (Real.arccos z) * -(1 / Real.sqrt (1-z^2))) z at h
  rw [h.deriv,Real.sin_arccos,neg_mul_neg,mul_one_div]

/-- The actual tangential derivative of the angular cutoff is bounded
by b(r), even at either angular pole. -/
theorem normal_chain_area_radial_derivative_bound (hM : Hypersurface M)
    (x : E (n+2)) (hx : ‖x‖ = 1) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ Ioo 0 (Real.pi/2)) (hB : ∀ t,0 ≤ b t)
    (y : E (n+2)) (hy : y ∈ M) :
    let r := normalChainAngularRadius x y
    let l := fun z : E (n+2) => ⟪x,z⟫_ℝ
    let φ := normalChainAngularScalar b ∘ l
    ⟪surfaceGradient M l y,surfaceGradient M φ y⟫_ℝ ≤ Real.sin r*b r := by
  let r := normalChainAngularRadius x y
  let l := fun z : E (n+2) => ⟪x,z⟫_ℝ
  let φ := normalChainAngularScalar b ∘ l
  have hNorm : ‖surfaceTangent M y x‖ ≤ Real.sin r := by
    have hT : surfaceTangent M y (normalChainRadialVector x y) = -(surfaceTangent M y x) := by
      simp [normalChainRadialVector,map_sub,map_smul,surfaceTangent_position_zero hM hy]
    rw [← norm_neg (surfaceTangent M y x),← hT]
    exact (surfaceTangent_norm_le hM hy _).trans_eq (normal_chain_radial_vector_norm x y hx (hM.2.2.1 _ hy))
  have hsin : 0 ≤ Real.sin r :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hcos : l y = ⟪x,y⟫_ℝ := rfl
  change ⟪surfaceGradient M l y,surfaceGradient M φ y⟫_ℝ ≤ Real.sin r*b r
  rw [surfaceGradient_volume_comp_scalar (normalChainAngularScalar b) l y
    ((normal_chain_angular_scalar_smooth hb hs).differentiable (by simp) _) ((innerSL ℝ x).differentiableAt),
    local_surfaceGradient_linear,real_inner_smul_right,real_inner_self_eq_norm_sq,
    normal_chain_angular_scalar_derivative hb hs]
  change (b r / Real.sin r) * ‖surfaceTangent M y x‖^2 ≤ Real.sin r*b r
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  by_cases h : Real.sin r = 0
  · simp [h]
  calc
    _ ≤ (b r/Real.sin r)*(Real.sin r)^2 :=
      mul_le_mul_of_nonneg_left hSq (div_nonneg (hB _) hsin)
    _ = _ := by field_simp [h]

/-- Genuine weighted minimal-area scalar radial inequality from
the intrinsic Green identity for the ambient linear coordinate.
The divergence source is the actual tangential derivative of a². -/
theorem normal_chain_area_weighted_radial (hM : Hypersurface M)
    (a : E (n+2) → ℝ) (ha : ContDiff ℝ ∞ a)
    (x : E (n+2)) (hx : ‖x‖ = 1)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 (Real.pi/2))
    (hB : ∀ t,0 ≤ b t) :
    let r y := normalChainAngularRadius x y
    (∫ y, (a y)^2 * ((n:ℝ)*(Real.cos (r y)*normalChainRadialCutoff b (r y)) -
      Real.sin (r y)*b (r y)) ∂surfaceMeasure M) ≤
      ∫ y, (2* |a y| *‖surfaceGradient M a y‖) *
        (Real.sin (r y)*normalChainRadialCutoff b (r y)) ∂surfaceMeasure M := by
  let r y := normalChainAngularRadius x y
  let l := fun z : E (n+2) => ⟪x,z⟫_ℝ
  let φ := normalChainAngularScalar b ∘ l
  let F (y : E (n+2)) := a y^2*φ y
  have hl : ContDiff ℝ ∞ l := (innerSL ℝ x).contDiff
  have hφ : ContDiff ℝ ∞ φ := (normal_chain_angular_scalar_smooth hb hs).comp hl
  have hF : ContDiff ℝ ∞ F := (ha.pow 2).mul hφ
  have hGreen := Green.green_first hM hl (continuous_const.mul hl.continuous).continuousOn
    (isLaplacian_local_linear hM x) hF
  unfold dirichletForm at hGreen
  have hAE : ∀ᵐ y ∂surfaceMeasure M, y ∈ M := ae_restrict_mem hM.1.measurableSet
  let P y := surfaceGradient M l y
  let G y := surfaceGradient M a y
  let D y := surfaceGradient M φ y
  have hGrad (y : E (n+2)) : surfaceGradient M F y =
      (a y)^2 • D y + (2*a y*φ y) • G y := by
    rw [local_surfaceGradient_product M (fun z=>a z^2) φ y
      ((ha.pow 2).differentiable (by simp) y) (hφ.differentiable (by simp) y)]
    have hSq : surfaceGradient M (fun z=>a z^2) y = (2*a y) • G y := by
      have h := local_surfaceGradient_product M a a y (ha.differentiable (by simp) y)
        (ha.differentiable (by simp) y)
      convert h using 1
      · simp only [pow_two]
      · rw [← add_smul]
        congr 1
        ring
    rw [hSq,smul_smul,mul_comm (φ y),mul_assoc (2:ℝ)]
  have hPg : ContinuousOn P M := continuousOn_surfaceGradient hM.2.2.2.1 (hl.of_le (by simp))
  have hGg : ContinuousOn G M := continuousOn_surfaceGradient hM.2.2.2.1 (ha.of_le (by simp))
  have hDg : ContinuousOn D M := continuousOn_surfaceGradient hM.2.2.2.1 (hφ.of_le (by simp))
  have hI₁ : Integrable (fun y=>a y^2*⟪P y,D y⟫_ℝ) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM ((ha.continuous.pow 2).continuousOn.mul (hPg.inner hDg))
  have hI₂ : Integrable (fun y=> (2*a y*φ y)*⟪P y,G y⟫_ℝ) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (((continuous_const.mul ha.continuous).mul hφ.continuous).continuousOn.mul (hPg.inner hGg))
  have hIntEq : (∫ y, ⟪P y,surfaceGradient M F y⟫_ℝ ∂surfaceMeasure M) =
      (∫ y, a y^2*⟪P y,D y⟫_ℝ ∂surfaceMeasure M)+
      ∫ y, (2*a y*φ y)*⟪P y,G y⟫_ℝ ∂surfaceMeasure M := by
    rw [← integral_add hI₁ hI₂]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change ⟪P y,surfaceGradient M F y⟫_ℝ =
        a y^2*⟪P y,D y⟫_ℝ + (2*a y*φ y)*⟪P y,G y⟫_ℝ
      rw [hGrad,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rw [hIntEq] at hGreen
  have hLeft (y : E (n+2)) (hy : y∈M) : -(F y * (-(n:ℝ)*l y)) =
      a y^2*((n:ℝ)*(Real.cos (r y)*normalChainRadialCutoff b (r y))) := by
    have hxy := abs_real_inner_le_norm x y
    rw [hx,hM.2.2.1 y hy,mul_one] at hxy
    have hc := Real.cos_arccos (abs_le.mp hxy).1 (abs_le.mp hxy).2
    change Real.cos (r y) = l y at hc
    rw [hc]
    change -(a y^2*normalChainRadialCutoff b (r y)*(-(n:ℝ)*l y)) = _
    ring
  have hRight (y : E (n+2)) (hy : y∈M) :
      (2*a y*φ y)*⟪P y,G y⟫_ℝ ≤
        (2* |a y| *‖G y‖)*(Real.sin (r y)*normalChainRadialCutoff b (r y)) := by
    have hP : ‖P y‖ ≤ Real.sin (r y) := by
      rw [show P y = surfaceTangent M y x from local_surfaceGradient_linear M x y]
      have hT : surfaceTangent M y (normalChainRadialVector x y) = -(surfaceTangent M y x) := by
        simp [normalChainRadialVector,map_sub,map_smul,surfaceTangent_position_zero hM hy]
      rw [← norm_neg (surfaceTangent M y x),← hT]
      exact (surfaceTangent_norm_le hM hy _).trans_eq (normal_chain_radial_vector_norm x y hx (hM.2.2.1 _ hy))
    have hφ₀ : 0 ≤ φ y := integral_nonneg (indicator_nonneg fun t _ => hB t)
    calc
      _ ≤ |(2*a y*φ y)*⟪P y,G y⟫_ℝ| := le_abs_self _
      _ = (2* |a y| *φ y)* |⟪P y,G y⟫_ℝ| := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hφ₀];norm_num
      _ ≤ (2* |a y| *φ y)*(‖P y‖*‖G y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ (2* |a y| *φ y)*(Real.sin (r y)*‖G y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) (by positivity)
      _ = _ := by change _ = (2* |a y| *‖G y‖)*(Real.sin (r y)*φ y); ring
  have hL₂ (y : E (n+2)) (hy : y∈M) :
      a y^2*⟪P y,D y⟫_ℝ ≤ a y^2*(Real.sin (r y)*b (r y)) :=
    mul_le_mul_of_nonneg_left (normal_chain_area_radial_derivative_bound hM x hx hb hs hB y hy) (sq_nonneg _)
  have hr : Continuous r := Real.continuous_arccos.comp hl.continuous
  have hW : Continuous (fun y => Real.sin (r y)*b (r y)) :=
    (Real.continuous_sin.comp hr).mul (hb.continuous.comp hr)
  have hZ : Continuous (fun y => Real.sin (r y)*normalChainRadialCutoff b (r y)) :=
    (Real.continuous_sin.comp hr).mul hφ.continuous
  have hJ₁ : Integrable (fun y=>a y^2*(Real.sin (r y)*b (r y))) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM ((ha.continuous.pow 2).mul hW).continuousOn
  have hJ₂ : Integrable (fun y=>(2*|a y| *‖G y‖)*(Real.sin (r y)*normalChainRadialCutoff b (r y))) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM
    (((continuous_const.mul ha.continuous.abs).continuousOn.mul hGg.norm).mul hZ.continuousOn)
  have hN₁ := integral_mono_ae hI₁ hJ₁ (hAE.mono hL₂)
  have hN₂ := integral_mono_ae hI₂ hJ₂ (hAE.mono hRight)
  have hC : Continuous (fun y => a y^2*((n:ℝ)*(Real.cos (r y)*normalChainRadialCutoff b (r y)))) :=
    (ha.continuous.pow 2).mul (((Real.continuous_cos.comp hr).mul hφ.continuous).const_mul _)
  have hGreen' : (∫ y, a y^2*⟪P y,D y⟫_ℝ ∂surfaceMeasure M)+
      (∫ y, (2*a y*φ y)*⟪P y,G y⟫_ℝ ∂surfaceMeasure M) =
        ∫ y, a y^2*((n:ℝ)*(Real.cos (r y)*normalChainRadialCutoff b (r y))) ∂surfaceMeasure M := by
    rw [hGreen,← integral_neg]
    exact integral_congr_ae (hAE.mono hLeft)
  change (∫ y, a y^2*((n:ℝ)*(Real.cos (r y)*normalChainRadialCutoff b (r y)) -
    Real.sin (r y)*b (r y)) ∂surfaceMeasure M) ≤ _
  simp_rw [mul_sub]
  rw [integral_sub (surface_integrable_of_continuousOn hM hC.continuousOn) hJ₁]
  linarith only [hN₁,hN₂,hGreen']

end YauGap.Spectral
