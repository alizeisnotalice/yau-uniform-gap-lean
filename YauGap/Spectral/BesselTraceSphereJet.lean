module

public import YauGap.Spectral.BesselTraceMovingContinuous
public import YauGap.Limit.PoissonJet

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal ContDiff MeasureTheory Topology InnerProductSpace

namespace YauGap.Spectral

open YauGap.Limit YauGap.Harmonic YauGap.Geometry

variable {n : ℕ}

theorem bessel_trace_lp_energy {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) (p : Lp V 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖p x‖^2) ∂μ) = ENNReal.ofReal (‖p‖^2) := by
  have hM : MemLp (p : X → V) 2 μ := Lp.memLp p
  have hI : Integrable (fun x => ‖p x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => sq_nonneg _),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem bessel_trace_sphere_volume_eq (n : ℕ) :
    sphereVolume n = (μHE[n+1] : Measure (E (n+2))).restrict (sphere 0 1) := by
  change (μHE[n+1] : Measure (E (n+2))).restrict (unitSphere n) = _
  congr 1
  ext x
  simp [unitSphere]

/-- The true mean-zero jet space supplies ordinary smooth spherical
approximants of every actual continuous volume representative. These
come from its defining norm closure, so the approximate energy is
bounded by the norm of the original jet. -/
theorem bessel_trace_actual_sphere_jet_approx (p : sphereMeanZeroSpace n)
    (g : E (n+2) → ℝ) (hg : Continuous g)
    (hValue : (sphereValueL2 n p.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] g) :
    ∃ f : ℕ → E (n+2) → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧
      Tendsto (fun j => ∫⁻ x in sphere (0 : E (n+2)) 1,
        ENNReal.ofReal (‖f j x-g x‖^2) ∂(μHE[n+1] : Measure (E (n+2)))) atTop (𝓝 0) ∧
      (∀ j, (∫⁻ x in sphere (0 : E (n+2)) 1,
        ENNReal.ofReal (‖f j x‖^2 + ‖Sampling.sphereVolumeGradient (f j) x‖^2)
          ∂(μHE[n+1] : Measure (E (n+2)))) ≤ ENNReal.ofReal ((‖p‖+1)^2)) := by
  classical
  let Q := centeredSphereJetIn n
  have hA (j : ℕ) : ∃ a : CenteredSphereTests n, dist (Q a) p < 1/((j:ℝ)+1) := by
    have hd := (denseRange_centeredSphereJetIn n) p
    obtain ⟨q, ⟨a, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp hd _ (by positivity : 0 < (1:ℝ)/((j:ℝ)+1))
    exact ⟨a, by rwa [dist_comm]⟩
  choose a ha using hA
  let f (j : ℕ) := (a j).val.val
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := (a j).val.property
  let z (j : ℕ) := Q (a j)
  have hz : Tendsto z atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ => dist_nonneg)
      (.of_forall fun j => (ha j).le)
  have hzNorm (j : ℕ) : ‖z j‖ ≤ ‖p‖+1 := by
    have hab := (ha j).le.trans ((div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1:ℝ) ≤ (j:ℝ)+1))
    calc
      _ = ‖(z j-p)+p‖ := by rw [sub_add_cancel]
      _ ≤ ‖z j-p‖+‖p‖ := norm_add_le _ _
      _ ≤ _ := by rw [← dist_eq_norm]; linarith
  have hZ (j : ℕ) : (z j).val = sideJetL2 (unitSphere n) (f j) (hf j) := rfl
  refine ⟨f, hf, ?_, ?_⟩
  · let V (j : ℕ) := sphereValueL2 n ((z j).val - p.val)
    have hz' : Tendsto (fun j => (z j).val) atTop (𝓝 p.val) := continuous_subtypeVal.continuousAt.tendsto.comp hz
    have hV : Tendsto V atTop (𝓝 0) := by
      have h := ((sphereValueL2 n).continuous.tendsto (p.val-p.val)).comp (hz'.sub_const p.val)
      simpa only [sub_self, map_zero, V, Function.comp_def] using h
    have H (j : ℕ) : (∫⁻ x in sphere (0 : E (n+2)) 1,
        ENNReal.ofReal (‖f j x-g x‖^2) ∂(μHE[n+1] : Measure (E (n+2)))) =
          ENNReal.ofReal (‖V j‖^2) := by
      rw [← bessel_trace_sphere_volume_eq, ← sideMeasure_unitSphere, ← bessel_trace_lp_energy]
      apply lintegral_congr_ae
      have hVal := sphereValueL2_smooth_ae (f j) (hf j)
      have hG : (sphereValueL2 n p.val : E (n+2) → ℝ) =ᵐ[sideMeasure (unitSphere n)] g := by
        exact hValue.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))
      have heq : V j = sphereValueL2 n (z j).val - sphereValueL2 n p.val := map_sub _ _ _
      rw [heq, hZ]
      filter_upwards [hVal, hG, Lp.coeFn_sub (sphereValueL2 n (sideJetL2 (unitSphere n) (f j) (hf j)))
        (sphereValueL2 n p.val)] with x hx hy hz
      rw [hz, Pi.sub_apply, hx, hy]
    simp_rw [H]
    simpa only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hV.norm.pow 2)
  · intro j
    rw [← bessel_trace_sphere_volume_eq, ← sideMeasure_unitSphere]
    have H : (∫⁻ x, ENNReal.ofReal (‖f j x‖^2 +
           ‖Sampling.sphereVolumeGradient (f j) x‖^2) ∂sideMeasure (unitSphere n)) =
          ENNReal.ofReal (‖(z j).val‖^2) := by
      rw [← bessel_trace_lp_energy, hZ]
      apply lintegral_congr_ae
      filter_upwards [sideJetL2_ae (D := unitSphere n) (f j) (hf j)] with x hx
      rw [hx, roundJet, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [H]
    apply ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hzNorm j) 2)

end YauGap.Spectral
