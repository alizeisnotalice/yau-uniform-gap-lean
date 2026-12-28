module

public import YauGap.Spectral.BesselTraceContraction
public import YauGap.Spectral.BesselTraceRadialData
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual spherical radial distribution of a tangent tensor with
density bounded by the identity. The only divergence assumption is
the ordinary distributional identity for all smooth tangent tests. -/
noncomputable def besselTraceRadialOfTensor {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E)
    (η ξ : Measure (BesselTraceSphere E)) [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (n : ℕ) (x : BesselTraceSphere E)
    (C : BesselTraceSphere E → E →L[ℝ] E) (D : BesselTraceSphere E → E)
    (hC : Measurable C) (hD : Measurable D)
    (hCtan : ∀ (y : BesselTraceSphere E) w, ⟪(y : E), C y w⟫_ℝ = 0)
    (hCb : ∀ y w, 0 ≤ ⟪w, C y w⟫_ℝ ∧ ⟪w, C y w⟫_ℝ ≤ ‖w‖^2)
    (hCtr : ∀ y, (∑ j, ⟪e j, C y (e j)⟫_ℝ) = n)
    (hDb : ∀ y, ‖D y‖ ≤ 1)
    (hDiv : ∀ Y : E → E, ContDiff ℝ ∞ Y →
      (∀ y : BesselTraceSphere E, ⟪Y (y : E), (y : E)⟫_ℝ = 0) →
      (∫ y, ∑ j, ⟪(fderiv ℝ Y (y : E)) (Geometry.roundProjection (y : E) (e j)),
          C y (e j)⟫_ℝ ∂η) = -(∫ y, ⟪Y (y : E), D y⟫_ℝ ∂ξ)) :
    BesselTraceRadialDistribution η ξ n x := by
  let r := besselTraceAngularRadius x
  let u (y : BesselTraceSphere E) := normalChainRadialUnit (x : E) (y : E)
  let q (y : BesselTraceSphere E) := ⟪u y, C y (u y)⟫_ℝ
  let d (y : BesselTraceSphere E) := ⟪u y, D y⟫_ℝ
  have hRn : ∀ z : BesselTraceSphere E, ‖(z : E)‖ = 1 :=
    fun z => by simpa only [mem_sphere, dist_zero_right] using z.property
  have hUn (y : BesselTraceSphere E) : ‖u y‖ ≤ 1 :=
    bessel_trace_radial_unit_norm_le (x : E) (y : E) (hRn x) (hRn y)
  have hRm : Measurable r := (bessel_trace_angular_radius_continuous x).measurable
  have hSubM : Measurable (Subtype.val : BesselTraceSphere E → E) := continuous_subtypeVal.measurable
  have hUm : Measurable u := by
    have hVec : Measurable (fun y : BesselTraceSphere E => normalChainRadialVector (x : E) (y : E)) :=
      ((Measurable.inner measurable_const hSubM).smul hSubM).sub measurable_const
    exact ((Real.continuous_sin.measurable.comp hRm).inv).smul hVec
  have hEval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hQm : Measurable q := hUm.inner (hEval.measurable.comp (hC.prodMk hUm))
  have hDm : Measurable d := hUm.inner hD
  have hSq (y : BesselTraceSphere E) : 0 ≤ q y ∧ q y ≤ 1 :=
    ⟨(hCb y (u y)).1, (hCb y (u y)).2.trans
      (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (u y)) (hUn y) 2)⟩
  have hAbs (y : BesselTraceSphere E) : |d y| ≤ 1 :=
    (abs_real_inner_le_norm (u y) (D y)).trans
      (by simpa only [one_mul] using mul_le_mul (hUn y) (hDb y) (norm_nonneg _) zero_le_one)
  refine besselTraceRadialFromDensities η ξ n x q d hQm hDm hSq hAbs (fun b hb hs => ?_)
  let Y := besselTraceSphereCutoff (x : E) b
  have hTest := hDiv Y (bessel_trace_sphere_cutoff_smooth (x : E) hb hs)
    (fun y => bessel_trace_sphere_cutoff_tangent (x : E) (y : E) (hRn y) b)
  have hT (y : BesselTraceSphere E) :
      (∑ j, ⟪(fderiv ℝ Y (y : E)) (Geometry.roundProjection (y : E) (e j)),
          C y (e j)⟫_ℝ) =
        (n : ℝ) * (Real.cos (r y) * normalChainRadialCutoff b (r y)) -
          q y * (Real.sin (r y) * b (r y)) := by
    have h := bessel_trace_sphere_cutoff_trace e (x : E) (y : E) (hRn x) (hRn y)
      (C y) (hCtan y) n (hCtr y) hb hs
    exact h.trans (by dsimp only [q, r, u, besselTraceAngularRadius, normalChainAngularRadius]; ring)
  have hV (y : BesselTraceSphere E) :
      ⟪Y (y : E), D y⟫_ℝ = d y * (Real.sin (r y) * normalChainRadialCutoff b (r y)) := by
    have hN := normal_chain_radial_vector_norm (x : E) (y : E) (hRn x) (hRn y)
    change ‖normalChainRadialVector (x : E) (y : E)‖ = Real.sin (r y) at hN
    have hRel : normalChainRadialVector (x : E) (y : E) = Real.sin (r y) • u y := by
      by_cases hS : Real.sin (r y) = 0
      · rw [hS, zero_smul]
        exact norm_eq_zero.mp (hN.trans hS)
      · change _ = Real.sin (r y) • (Real.sin (r y))⁻¹ • normalChainRadialVector (x : E) (y : E)
        rw [smul_smul, mul_inv_cancel₀ hS, one_smul]
    change ⟪normalChainRadialCutoff b (r y) • normalChainRadialVector (x : E) (y : E), D y⟫_ℝ = _
    rw [hRel, real_inner_smul_left, real_inner_smul_left]
    dsimp only [d]
    ring
  simp_rw [hT, hV] at hTest
  let a (t : ℝ) := (n : ℝ) * (Real.cos t * normalChainRadialCutoff b t)
  let w (t : ℝ) := Real.sin t * b t
  have hCut := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
  have hContA : Continuous a := (Real.continuous_cos.mul hCut).const_mul _
  have hContW : Continuous w := Real.continuous_sin.mul hb.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (continuous_abs.comp hContA)).bddAbove
  obtain ⟨N, hN⟩ := (isCompact_Icc.image (continuous_abs.comp hContW)).bddAbove
  have hR (y : BesselTraceSphere E) : r y ∈ Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hAI : Integrable (fun y => a (r y)) η :=
    (integrable_const M).mono' (hContA.measurable.comp hRm).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, Function.comp_def] using hM ⟨r y, hR y, rfl⟩)
  have hWI : Integrable (fun y => q y * w (r y)) η := by
    refine (integrable_const N).mono' (hQm.mul (hContW.measurable.comp hRm)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hSq y).1, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (hSq y).2 (abs_nonneg _)).trans
      (by simpa only [one_mul, Function.comp_def] using hN ⟨r y, hR y, rfl⟩))
  change (∫ y, a (r y) - q y * w (r y) ∂η) = _ at hTest
  rw [integral_sub hAI hWI, show (∫ y, a (r y) ∂η) =
    (n : ℝ) * (∫ y, Real.cos (r y) * normalChainRadialCutoff b (r y) ∂η) from
      integral_const_mul _ _] at hTest
  exact hTest

end YauGap.Spectral
