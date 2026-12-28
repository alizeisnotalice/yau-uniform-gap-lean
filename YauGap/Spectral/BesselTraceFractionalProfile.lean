module

public import YauGap.Spectral.BesselTraceChartApprox
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal FourierTransform SchwartzMap Topology

namespace YauGap.Spectral

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual Bessel-potential squared norm of a localized profile.
Fourier transform is Euclidean with the same normalization as
besselTraceSchwartzEnergy; it is defined before proving the trace. -/
def besselTraceProfileEnergy (β:ℝ) (g:E→ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (1+‖ξ‖^2)^β * ENNReal.ofReal (‖𝓕 g ξ‖^2)

theorem bessel_trace_schwartz_profile_energy (β:ℝ) (g:𝓢(E,ℂ)) :
    besselTraceSchwartzEnergy β g = besselTraceProfileEnergy β g := by
  unfold besselTraceSchwartzEnergy besselTraceProfileEnergy
  simp only [SchwartzMap.fourier_coe]

/-- Normalized nonnegative real mollification is a multiplier of size
at most one on the *actual* Euclidean Fourier transform. -/
theorem bessel_trace_mollify_fourier_le (g:E→ℂ) (hg:Continuous g) (hG:HasCompactSupport g)
    (i:ℕ) (ξ:E) :
    ‖𝓕 (besselTraceMollify volume g i) ξ‖ ≤ ‖𝓕 g ξ‖ := by
  let φ : ContDiffBump (0:E) := besselTraceApproxBump i
  let v (x:E) : ℂ := φ.normed volume x
  have hv : Integrable v := by
    apply ((φ.integrable_normed (μ:=volume)).norm).mono'
    · exact (Complex.continuous_ofReal.comp (φ.continuous_normed (μ:=volume))).aestronglyMeasurable
    · filter_upwards [] with x
      simp [v,Complex.norm_real]
  have hV : ‖𝓕 v ξ‖ ≤ 1 := by
    refine (Real.norm_fourier_le_integral_norm v ξ).trans ?_
    have hE : (fun x=>‖v x‖)=(φ.normed volume :E→ℝ) := by
      funext x
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) x))
    rw [hE,φ.integral_normed]
  have hc : besselTraceMollify volume g i=v ⋆[mul ℂ ℂ] g := by
    funext x
    rw [besselTraceMollify,convolution_def,convolution_def]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [lsmul_apply,mul_apply',v,φ,Complex.real_smul]
  rw [hc,Real.fourier_mul_convolution_eq hv (hg.integrable_of_hasCompactSupport hG),norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hV

theorem bessel_trace_mollify_profile_energy_le (β:ℝ) (g:E→ℂ) (hg:Continuous g)
    (hG:HasCompactSupport g) (i:ℕ) :
    besselTraceProfileEnergy β (besselTraceMollify volume g i) ≤ besselTraceProfileEnergy β g := by
  unfold besselTraceProfileEnergy
  exact lintegral_mono fun ξ=>mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (bessel_trace_mollify_fourier_le g hg hG i ξ) 2)) _

/-- Genuine smooth compactly supported Schwartz approximations to a
continuous compact profile, with no loss of its order-β Fourier
energy, and ordinary pointwise convergence. -/
theorem bessel_trace_fractional_profile_approx (β:ℝ) (g:E→ℂ) (hg:Continuous g)
    (hG:HasCompactSupport g) :
    ∃ a:ℕ→𝓢(E,ℂ), (∀ x,Tendsto (fun i=>a i x) atTop (𝓝 (g x))) ∧
      ∀ i,besselTraceSchwartzEnergy β (a i)≤besselTraceProfileEnergy β g := by
  let u (i:ℕ) := besselTraceMollify volume g i
  have hu (i:ℕ) : ContDiff ℝ ∞ (u i) := bessel_trace_mollify_smooth _ g hg i
  have hU (i:ℕ) : HasCompactSupport (u i) := bessel_trace_mollify_compact _ g hG i
  let a (i:ℕ) := (hU i).toSchwartzMap (hu i)
  refine ⟨a,fun x=>bessel_trace_mollify_pointwise volume g hg x,fun i=>?_⟩
  rw [bessel_trace_schwartz_profile_energy]
  exact bessel_trace_mollify_profile_energy_le β g hg hG i

variable {S:Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

/-- The actual Hβ restriction inequality for every continuous compactly
supported coordinate profile, independently of H¹ and independently
of any specified sequence of approximants. -/
theorem bessel_trace_chart_fractional (K₀:Set E) (hCpt:IsCompact K₀)
    (ψ:K₀→S) (hψ:MeasurableEmbedding ψ) (L:ℝ) (hL:1≤L)
    (hLip:∀ z x,dist (ψ z) (ψ x)≤L*dist z x)
    (n:ℕ) (hn:0<n) (hDim:Module.finrank ℝ E=n+1)
    {β:ℝ} (hβ₀:1/2<β) (hβ₁:β<1) :
    ∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ (η:Measure S) (K:ℝ),0 ≤ K →
      (∀ x r,0 < r → r ≤ 1 → η (ball x r)≤ENNReal.ofReal (K*r^n))→
      ∀ g:E→ℂ,Continuous g→HasCompactSupport g→
        (∫⁻ y:K₀,ENNReal.ofReal (‖(g y).re‖^2) ∂η.comap ψ)≤
          C * ENNReal.ofReal K * besselTraceProfileEnergy β g := by
  obtain ⟨C,hC,hTrace⟩ := bessel_trace_chart_schwartz_bound K₀ hCpt ψ hψ L hL hLip n hn hDim hβ₀ hβ₁
  refine ⟨C,hC,fun η K hK hη g hg hG=>?_⟩
  obtain ⟨a,hA,hE⟩ := bessel_trace_fractional_profile_approx β g hg hG
  let q (i:ℕ) (y:K₀) := ENNReal.ofReal (‖(a i y).re‖^2)
  have hq (i:ℕ) : Measurable (q i) :=
    (((Complex.continuous_re.comp (a i).continuous).comp continuous_subtypeVal).norm.pow 2).measurable.ennreal_ofReal
  have hP (y:K₀) : Filter.liminf (fun i=>q i y) atTop=ENNReal.ofReal (‖(g y).re‖^2) :=
    (ENNReal.tendsto_ofReal (((Complex.continuous_re.tendsto (g y)).comp (hA y)).norm.pow 2)).liminf_eq
  let Z := C * ENNReal.ofReal K * besselTraceProfileEnergy β g
  have hZ (i:ℕ) : (∫⁻ y:K₀,q i y ∂η.comap ψ)≤Z :=
    (hTrace η K hK hη (a i)).trans (mul_le_mul_right (hE i) _)
  calc
    _ = ∫⁻ y:K₀,Filter.liminf (fun i=>q i y) atTop ∂η.comap ψ := by simp_rw [hP]
    _ ≤ Filter.liminf (fun i=>∫⁻ y:K₀,q i y ∂η.comap ψ) atTop := lintegral_liminf_le hq
    _ ≤ Filter.liminf (fun _:ℕ=>Z) atTop := Filter.liminf_le_liminf (.of_forall hZ)
    _ = _ := tendsto_const_nhds.liminf_eq

end YauGap.Spectral
