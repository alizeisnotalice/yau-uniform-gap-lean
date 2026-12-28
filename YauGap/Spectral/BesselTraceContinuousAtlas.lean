module

public import YauGap.Spectral.BesselTraceWeightedProfile
public import YauGap.Spectral.BesselTraceChartApprox

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal ContDiff MeasureTheory Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform trace on the sphere for its continuous pointwise
representative, from strong L² smooth approximations and an actual
bound on the intrinsic first-order energies. Constants depend only on
the fixed sphere and β, not the particular growth measure. -/
theorem bessel_trace_continuous_atlas (n : ℕ) (hn : 0 < n)
    (hDim : Module.finrank ℝ E = (n+1)+1) {β : ℝ}
    (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧
      ∀ (η : Measure (BesselTraceSphere E)) (K : ℝ), 0 ≤ K →
        (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K*r^n)) →
      ∀ (g : E → ℝ), Continuous g →
      ∀ (f : ℕ → E → ℝ), (∀ j, ContDiff ℝ ∞ (f j)) →
        Tendsto (fun j => ∫⁻ x in sphere (0 : E) 1,
          ENNReal.ofReal (‖f j x-g x‖^2) ∂(μHE[n+1] : Measure E)) atTop (𝓝 0) →
      ∀ B : ℝ≥0∞, (∀ j, (∫⁻ x in sphere (0 : E) 1,
        ENNReal.ofReal (‖f j x‖^2 + ‖Sampling.sphereVolumeGradient (f j) x‖^2) ∂(μHE[n+1] : Measure E)) ≤ B) →
      (∫⁻ x, ENNReal.ofReal (‖g (x : E)‖^2) ∂η) ≤
        C * ENNReal.ofReal K *
          (∫⁻ x in sphere (0 : E) 1, ENNReal.ofReal (‖g x‖^2) ∂(μHE[n+1] : Measure E))^(1-β) *
          ((∫⁻ x in sphere (0 : E) 1, ENNReal.ofReal (‖g x‖^2) ∂(μHE[n+1] : Measure E)) + D * B)^β := by
  classical
  obtain ⟨s, hs⟩ := bessel_trace_atlas_finite (F := E)
  have hLocal (j : s) := bessel_trace_chart_continuous_bound (BesselTraceDisk j.val)
    (isCompact_closedBall _ _) (besselTraceAtlasMap j.val)
    (bessel_trace_atlas_embedding j.val) 2 (by norm_num)
    (fun z x => (bessel_trace_atlas_lipschitz j.val).dist_le_mul z x)
    n hn (bessel_trace_atlas_dimension j.val n hDim) hβ₀ hβ₁
  choose C hC hTrace using hLocal
  have hWeights (j : s) := bessel_trace_atlas_weight_extension s hs j
  choose W hW hWs hW₀ hWeq using hWeights
  have hx (j : s) : ‖(j.val : E)‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using j.val.property
  have hProfile (j : s) := bessel_trace_weighted_profile_gradient_bound (hx j)
    (bessel_trace_atlas_dimension j.val n hDim) (W j) (hW j) (hW₀ j)
  choose A hA hP using hProfile
  let c (j : s) := (n+1 : ℝ≥0∞) * ENNReal.ofReal (((2*Real.pi)^2)⁻¹) * A j
  let D := ∑ j, c j
  let N : ℝ≥0∞ := Fintype.card s
  let T := (N * ∑ j, C j) * N
  have hD : D ≠ ⊤ := ENNReal.sum_ne_top.mpr fun j _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (hA j)
  have hN : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hT : T ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hN (ENNReal.sum_ne_top.mpr fun j _ => hC j)) hN
  refine ⟨T, D, hT, hD, fun η K hK hBall g hg f hf hLim B hB => ?_⟩
  let d := ∫⁻ x in sphere (0 : E) 1, ENNReal.ofReal (‖g x‖^2) ∂(μHE[n+1] : Measure E)
  let e := d^(1-β) * (d+D*B)^β
  let u (j : s) (x : BesselTraceSphere E) := besselTraceAtlasWeight s j x * g x
  have hU (j : s) : Measurable (u j) :=
    (bessel_trace_atlas_weight_continuous s hs j).measurable.mul (hg.comp continuous_subtypeVal).measurable
  have hSum (x : BesselTraceSphere E) : (∑ j, u j x) = g x := by
    simp only [u, ← Finset.sum_mul, bessel_trace_atlas_weight_sum s hs x, one_mul]
  have hBound (j : s) : (∫⁻ x, ENNReal.ofReal (‖u j x‖^2) ∂η) ≤ C j * ENNReal.ofReal K * e := by
    let G := besselTraceChartProfile (j.val : E) (fun y => W j y*g y)
    let F (k : ℕ) := besselTraceChartProfile (j.val : E) (fun y => W j y*f k y)
    have hG : Continuous G := bessel_trace_chart_profile_continuous _ ((hW j).continuous.mul hg)
    have hGs : HasCompactSupport G := bessel_trace_chart_profile_compact _ _
    have hF (k : ℕ) : ContDiff ℝ ∞ (F k) := bessel_trace_chart_profile_smooth _ ((hW j).mul (hf k))
    have hFs (k : ℕ) : HasCompactSupport (F k) := bessel_trace_chart_profile_compact _ _
    have hDim' := bessel_trace_atlas_dimension j.val n hDim
    have hGd : (∫⁻ y, ENNReal.ofReal (‖G y‖^2)) ≤ d :=
      bessel_trace_weighted_profile_value_le (hx j) hDim' (W j) g
        (hW j).continuous.measurable hg.measurable (hW₀ j)
    have hLoc (k : ℕ) : (∫⁻ y, ENNReal.ofReal (‖F k y-G y‖^2)) ≤
        ∫⁻ x in sphere (0 : E) 1, ENNReal.ofReal (‖f k x-g x‖^2) ∂(μHE[n+1] : Measure E) := by
      have hEq := bessel_trace_weighted_profile_sub (j.val : E) (W j) (f k) g
      have he (y : ((ℝ ∙ (j.val : E))ᗮ : Submodule ℝ E)) : F k y-G y =
          besselTraceChartProfile (j.val : E) (fun y => W j y*(f k y-g y)) y := congrFun hEq y
      simp_rw [he]
      exact bessel_trace_weighted_profile_value_le (hx j) hDim' (W j) _
        (hW j).continuous.measurable ((hf k).continuous.sub hg).measurable (hW₀ j)
    have hLimF : Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (‖F k y-G y‖^2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
        (.of_forall fun _ => zero_le) (.of_forall hLoc)
    have hGF (k : ℕ) : (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (F k) y‖^2)) ≤ A j*B :=
      (hP j (f k) (hf k)).trans (mul_le_mul_right (hB k) _)
    have hRep (z : BesselTraceDisk j.val) : u j (besselTraceAtlasMap j.val z) = G z := by
      change besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
        g (besselTraceAtlasMap j.val z : E) =
          besselTraceLocalCutoff (j.val : E) z *
            (W j (Sampling.sphereVolumeSmoothChart (j.val : E) z) *
              g (Sampling.sphereVolumeSmoothChart (j.val : E) z))
      rw [(besselTraceLocalCutoff (j.val : E)).one_of_mem_closedBall z.property, one_mul,
        Sampling.sphereVolumeSmoothChart_eq _ _ (closedBall_subset_closedBall (by norm_num : (1/4 : ℝ) ≤ 1/2) z.property)]
      change _ = W j (besselTraceAtlasMap j.val z : E) * g (besselTraceAtlasMap j.val z : E)
      rw [hWeq j]
    rw [bessel_trace_chart_lintegral _ (bessel_trace_atlas_embedding j.val) η _
      ((hU j).norm.pow_const _).ennreal_ofReal (fun x hx => by
        simp only [u, bessel_trace_atlas_weight_zero s j x hx, zero_mul, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero])]
    simp_rw [hRep]
    have H := hTrace j η K hK hBall G hG hGs F hF hFs hLimF (A j*B) hGF
    refine H.trans ?_
    rw [mul_assoc (C j*ENNReal.ofReal K)]
    apply mul_le_mul_right
    apply mul_le_mul'
    · exact ENNReal.rpow_le_rpow hGd (sub_nonneg.mpr hβ₁.le)
    · apply ENNReal.rpow_le_rpow _ (by linarith)
      refine add_le_add hGd ?_
      rw [hDim', Nat.cast_add, Nat.cast_one, ← mul_assoc]
      change c j * B ≤ D * B
      exact mul_le_mul_left (Finset.single_le_sum (f := c) (fun _ _ => zero_le) (Finset.mem_univ j)) _
  simp_rw [← hSum]
  have H := bessel_trace_finite_sum η u hU (ENNReal.ofReal K) C (fun _ => e) hBound
  refine H.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [T, N, e]
  ac_rfl

end YauGap.Spectral
