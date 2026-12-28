module

public import YauGap.Spectral.BesselTraceAtlasSum
public import YauGap.Spectral.BesselTraceSchwartz
public import YauGap.Spectral.NormalChainCompactness

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The coordinate Sobolev energy of a Schwartz function, in the
frequency normalization of the Bessel kernel. -/
noncomputable def besselTraceSchwartzEnergy (β : ℝ) (u : 𝓢(E, ℂ)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (1 + ‖ξ‖^2) ^ β * ENNReal.ofReal (‖𝓕 u ξ‖^2)

/-- Plancherel identifies the squared L² norm of actual potential data
with the weighted Sobolev energy of the local function. -/
theorem bessel_trace_schwartz_energy_data (β : ℝ) (u : 𝓢(E, ℂ)) :
    (∫⁻ y, ENNReal.ofReal (‖besselTraceSchwartzData (β / 2) u y‖^2)) =
      besselTraceSchwartzEnergy β u := by
  let f := besselTraceSchwartzData (β / 2) u
  have hTem : (besselTraceWeight (β / 2) : E → ℂ).HasTemperateGrowth := by
    unfold besselTraceWeight
    fun_prop
  have hM (g : 𝓢(E, ℂ)) : Integrable (fun y => ‖g y‖^2) :=
    (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp
      (g.memLp 2 (by simp))
  have hOf (g : 𝓢(E, ℂ)) : ENNReal.ofReal (∫ y, ‖g y‖^2) = ∫⁻ y, ENNReal.ofReal (‖g y‖^2) :=
    ofReal_integral_eq_lintegral_ofReal (hM g) (ae_of_all _ fun _ => sq_nonneg _)
  have hFD (ξ : E) :
      𝓕 f ξ = besselTraceWeight (β / 2) ξ * 𝓕 u ξ := by
    dsimp only [f, besselTraceSchwartzData]
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hTem, smul_eq_mul]
  change (∫⁻ y, ENNReal.ofReal (‖f y‖^2)) = _
  rw [← hOf f, ← SchwartzMap.integral_norm_sq_fourier f, hOf (𝓕 f), besselTraceSchwartzEnergy]
  apply lintegral_congr
  intro ξ
  have hPos : 0 < (1 : ℝ) + ‖ξ‖^2 := by positivity
  have hPow : (((1 : ℝ) + ‖ξ‖^2)^(β/2))^2 = ((1 : ℝ) + ‖ξ‖^2)^β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPos.le]
    congr 1
    norm_num
  rw [hFD, norm_mul, besselTraceWeight, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hPos.le _), mul_pow, hPow,
    ENNReal.ofReal_mul (Real.rpow_nonneg hPos.le _), ENNReal.ofReal_rpow_of_pos hPos]

/-- Interpolation on the actual coordinate Fourier transform. Small
coordinate L² discrepancy and bounded coordinate H¹ energy imply the
vanishing of the order-β trace budget. -/
theorem bessel_trace_schwartz_energy_vanish (u : ℕ → 𝓢(E, ℂ)) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hL2 : Tendsto (fun i => ∫⁻ y, ENNReal.ofReal (‖u i y‖^2)) atTop (𝓝 0))
    (hH1 : ∀ i, besselTraceSchwartzEnergy 1 (u i) ≤ B) :
    Tendsto (fun i => besselTraceSchwartzEnergy β (u i)) atTop (𝓝 0) := by
  let q (y : E) := ENNReal.ofReal (1 + ‖y‖^2)
  let f (i : ℕ) (y : E) := ENNReal.ofReal (‖𝓕 (u i) y‖^2)
  have hq : AEMeasurable q (volume : Measure E) :=
    ((continuous_const.add (continuous_norm.pow (2 : ℕ))).measurable.ennreal_ofReal).aemeasurable
  have hf (i : ℕ) : AEMeasurable (f i) (volume : Measure E) :=
    (((𝓕 (u i)).continuous.norm.pow (2 : ℕ)).measurable.ennreal_ofReal).aemeasurable
  have hE (i : ℕ) : (∫⁻ y, f i y) = ∫⁻ y, ENNReal.ofReal (‖u i y‖^2) := by
    have hOf (g : 𝓢(E, ℂ)) : (∫⁻ y, ENNReal.ofReal (‖g y‖^2)) =
        ENNReal.ofReal (∫ y, ‖g y‖^2) := (ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp
        (g.memLp 2 (by simp))) (ae_of_all _ fun _ => sq_nonneg _)).symm
    dsimp only [f]
    rw [hOf (𝓕 (u i)), hOf (u i), SchwartzMap.integral_norm_sq_fourier]
  have hF : Tendsto (fun i => ∫⁻ y, f i y) atTop (𝓝 0) := by simpa only [hE] using hL2
  apply normal_chain_spectral_interpolation_limit (volume : Measure E) q hq f hf hβ₀ hβ₁ B hB hF
  intro i
  simpa only [besselTraceSchwartzEnergy, ENNReal.rpow_one] using hH1 i

set_option maxHeartbeats 700000 in
/-- Uniform spherical trace for functions whose finitely localized
coordinate profiles are realized by actual Schwartz functions. -/
theorem bessel_trace_sphere_from_schwartz (n : ℕ) (hn : 0 < n)
    (hDim : Module.finrank ℝ E = (n+1)+1) {β : ℝ} (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ (s : Finset (BesselTraceSphere E)) (C : ℝ≥0∞), C ≠ ∞ ∧
      (univ : Set (BesselTraceSphere E)) ⊆ (⋃ x ∈ s, ball x (1/4)) ∧
      ∀ (η : Measure (BesselTraceSphere E)) (K : ℝ), 0 ≤ K →
        (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K*r^n)) →
        ∀ (a : BesselTraceSphere E → ℝ)
          (g : ∀ j : s, 𝓢(((ℝ ∙ (j.val : E))ᗮ : Submodule ℝ E), ℂ)),
          Measurable a →
          (∀ (j : s) (z : BesselTraceDisk j.val),
            besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
                a (besselTraceAtlasMap j.val z) = (g j (↑z)).re) →
          (∫⁻ x, ENNReal.ofReal (‖a x‖^2) ∂η) ≤
            C * ENNReal.ofReal K * ∑ j, besselTraceSchwartzEnergy β (g j) := by
  obtain ⟨s, C, hC, hs, hTrace⟩ := bessel_trace_sphere_from_chart_potentials (F := E) n hn hDim hβ₀ hβ₁
  refine ⟨s, C, hC, hs, fun η K hK hη a g ha hg => ?_⟩
  have hβ : 0 < β := by linarith
  let f (j : s) (y : ((ℝ ∙ (j.val : E))ᗮ : Submodule ℝ E)) :=
    (besselTraceSchwartzData (β / 2) (g j) y).re
  have hf (j : s) : Measurable (f j) :=
    Complex.continuous_re.measurable.comp (besselTraceSchwartzData (β / 2) (g j)).continuous.measurable
  refine (hTrace η K hK hη a f ha hf (fun j z =>
    (hg j z).trans (bessel_trace_schwartz_real_potential hβ (g j) z).symm)).trans ?_
  apply mul_le_mul_right _ (C * ENNReal.ofReal K)
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← bessel_trace_schwartz_energy_data β (g j)]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2)

end YauGap.Spectral
