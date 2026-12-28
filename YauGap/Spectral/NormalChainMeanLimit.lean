module

public import YauGap.Spectral.NormalChainMeanOffset

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Intrinsic YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

/-- The actual area-mean offset has precisely the interpolation
bound of the continuous volume-centered jet. -/
theorem normal_chain_offset_interpolation (n : ℕ) (hn : 0 < n) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧
      ∀ {M : Set (E (n+2))} (hM : Hypersurface M) (r : ℝ)
      (g : testSpace hM) (p : sphereMeanZeroSpace n)
      (a v w : E (n+2) → ℝ) (ha : Continuous a) (hv : Continuous v) (hw : Continuous w) (d : ℝ),
      (embed hM g).val = surfaceL2 hM a ha →
      (∀ x, v x = w x+d) →
      EqOn v (fun x => (Real.sqrt r)⁻¹ * a x) M →
      (sphereValueL2 n p.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] w →
      ENNReal.ofReal (d^2) ≤
        C * (ENNReal.ofReal (‖sphereValueL2 n p.val‖^2))^(1-(3/4:ℝ)) *
          (ENNReal.ofReal (‖sphereValueL2 n p.val‖^2) +
            D * ENNReal.ofReal ((‖p‖+1)^2))^(3/4:ℝ) := by
  obtain ⟨C,D,hC,hD,h⟩ := bessel_trace_area_jet n hn (β := 3/4) (by norm_num) (by norm_num)
  refine ⟨C,D,hC,hD,?_⟩
  intro M hM r g p a v w ha hv hw d hga hRel hTrace hRep
  refine (ENNReal.ofReal_le_ofReal
    (normal_chain_mean_offset hM (r := r) g a v w ha hv hw d hga hRel hTrace).2).trans ?_
  let τ := areaProbability M
  let : IsProbabilityMeasure τ := normal_chain_area_probability_one hM
  have hAE : ∀ᵐ x ∂τ, x ∈ M := normal_chain_area_probability_ae hM
  obtain ⟨R,hR⟩ := hM.1.exists_bound_of_continuousOn hw.continuousOn
  have hm : MemLp w 2 τ := MemLp.of_bound hw.aestronglyMeasurable R (hAE.mono fun x hx => hR x hx)
  rw [ofReal_integral_eq_lintegral_ofReal hm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  simpa only [Real.norm_eq_abs, sq_abs] using h hM p w hw hRep

/-- Centered jets with bounded H¹ norm and vanishing scalar L² have
vanishing area mean through arbitrary moving minimal hypersurfaces.
The estimate holds with the true normalized trace point values. -/
theorem normal_chain_offset_tendsto_zero (hn : 0 < n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (r : ℕ → ℝ) (g : ∀ i, testSpace (hM i))
    (p : ℕ → sphereMeanZeroSpace n)
    (a v w : ℕ → E (n+2) → ℝ)
    (ha : ∀ i, Continuous (a i)) (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i))
    (d : ℕ → ℝ)
    (hga : ∀ i, (embed (hM i) (g i)).val = surfaceL2 (hM i) (a i) (ha i))
    (hRel : ∀ i x, v i x = w i x+d i)
    (hTrace : ∀ i, EqOn (v i) (fun x => (Real.sqrt (r i))⁻¹*a i x) (M i))
    (hRep : ∀ i, (sphereValueL2 n (p i).val : E (n+2) → ℝ) =ᵐ[sphereVolume n] w i)
    (K : ℝ) (hp : ∀ i, ‖p i‖ ≤ K)
    (hSmall : Tendsto (fun i => sphereValueL2 n (p i).val) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  obtain ⟨C,D,hC,hD,H⟩ := normal_chain_offset_interpolation n hn
  let B := ENNReal.ofReal ((K+1)^2)
  let s (i : ℕ) := ENNReal.ofReal (‖sphereValueL2 n (p i).val‖^2)
  let e (i : ℕ) := C * (s i)^(1-(3/4:ℝ)) * (s i+D*B)^(3/4:ℝ)
  have hK : 0 ≤ K := (norm_nonneg (p 0)).trans (hp 0)
  have hS : Tendsto s atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by norm_num : 2≠0), ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hSmall.norm.pow 2)
  have hs₀ : Tendsto (fun i => (s i)^(1-(3/4:ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < 1-(3/4:ℝ))] using hS.ennrpow_const (1-(3/4:ℝ))
  have hs₁ : Tendsto (fun i => (s i+D*B)^(3/4:ℝ)) atTop (𝓝 ((D*B)^(3/4:ℝ))) := by
    simpa only [zero_add] using (hS.add (tendsto_const_nhds (x := D*B))).ennrpow_const (3/4:ℝ)
  have hDB : (D*B)^(3/4:ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
  have hs₂ : Tendsto (fun i => C*(s i)^(1-(3/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) hs₀ (Or.inr hC)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, zero_mul] using ENNReal.Tendsto.mul hs₂ (Or.inr hDB) hs₁ (Or.inr ENNReal.zero_ne_top)
  have hd (i : ℕ) : ENNReal.ofReal ((d i)^2) ≤ e i := by
    apply (H (hM i) (r i) (g i) (p i) (a i) (v i) (w i) (ha i) (hv i) (hw i) (d i)
      (hga i) (hRel i) (hTrace i) (hRep i)).trans
    have hB : ENNReal.ofReal ((‖p i‖+1)^2) ≤ B :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith [hp i]) 2)
    change C * (s i)^(1-(3/4:ℝ)) * (s i+D*ENNReal.ofReal ((‖p i‖+1)^2))^(3/4:ℝ) ≤ e i
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (add_le_add_right (mul_le_mul_right hB D) (s i))
      (by norm_num : 0 ≤ (3/4:ℝ))) _
  have hLim : Tendsto (fun i => ENNReal.ofReal ((d i)^2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _ => zero_le) (.of_forall hd)
  have hSq : Tendsto (fun i => (d i)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLim
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.norm_eq_abs,Real.sqrt_zero,dist_zero_right] using hRoot

end YauGap.Spectral
