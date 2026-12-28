module

public import YauGap.Spectral.BesselTraceSphereJet

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal ContDiff MeasureTheory Topology InnerProductSpace
open YauGap.Harmonic YauGap.Limit YauGap.Geometry

namespace YauGap.Spectral

variable {n : ℕ}

theorem bessel_trace_sphere_value_difference (p q : sphereMeanZeroSpace n)
    (u v : E (n+2) → ℝ)
    (hu : (sphereValueL2 n p.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] u)
    (hv : (sphereValueL2 n q.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] v) :
    (sphereValueL2 n (p-q).val : E (n+2) → ℝ) =ᵐ[sphereVolume n] (fun x => u x-v x) := by
  change (sphereValueL2 n (p.val-q.val) : E (n+2) → ℝ) =ᵐ[sphereVolume n] _
  rw [map_sub]
  have h := (Lp.coeFn_sub (sphereValueL2 n p.val) (sphereValueL2 n q.val)).filter_mono
    (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  filter_upwards [h, hu, hv] with x hx hy hz
  rw [hx, Pi.sub_apply, hy, hz]

theorem bessel_trace_sphere_value_error (p q : sphereMeanZeroSpace n)
    (u v : E (n+2) → ℝ)
    (hu : (sphereValueL2 n p.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] u)
    (hv : (sphereValueL2 n q.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] v) :
    (∫⁻ x in sphere (0 : E (n+2)) 1, ENNReal.ofReal (‖u x-v x‖^2)
      ∂(μHE[n+1] : Measure (E (n+2)))) =
       ENNReal.ofReal (‖sphereValueL2 n p.val-sphereValueL2 n q.val‖^2) := by
  rw [← bessel_trace_sphere_volume_eq, ← sideMeasure_unitSphere, ← bessel_trace_lp_energy]
  apply lintegral_congr_ae
  have h := bessel_trace_sphere_value_difference p q u v hu hv
  change (sphereValueL2 n (p.val-q.val) : E (n+2) → ℝ) =ᵐ[sphereVolume n] _ at h
  rw [map_sub] at h
  filter_upwards [h.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))] with x hx
  rw [hx]

/-- The original moving trace conclusion for the actual spherical
H¹ jets (defined by the norm closure of smooth jets), with actual
continuous pointwise representatives. The radial distribution of the
moving tensors controls the measures. -/
theorem bessel_trace_moving_sphere_jets (hn : 0 < n)
    (η ξ : ℕ → Measure (BesselTraceSphere (E (n+2))))
    [∀ i, IsFiniteMeasure (η i)] [∀ i, IsFiniteMeasure (ξ i)]
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hη : ∀ i, η i univ ≤ ENNReal.ofReal M) (hξ : ∀ i, ξ i univ ≤ ENNReal.ofReal N)
    (D : ∀ i x, BesselTraceRadialDistribution (η i) (ξ i) n x)
    (p : ℕ → sphereMeanZeroSpace n) (q : sphereMeanZeroSpace n)
    (u : ℕ → E (n+2) → ℝ) (v : E (n+2) → ℝ)
    (hu : ∀ i, Continuous (u i)) (hv : Continuous v)
    (hU : ∀ i, (sphereValueL2 n (p i).val : E (n+2) → ℝ) =ᵐ[sphereVolume n] u i)
    (hV : (sphereValueL2 n q.val : E (n+2) → ℝ) =ᵐ[sphereVolume n] v)
    (K : ℝ) (hK : 0 ≤ K) (hp : ∀ i, ‖p i‖ ≤ K)
    (hClose : Tendsto (fun i => sphereValueL2 n (p i).val) atTop (𝓝 (sphereValueL2 n q.val))) :
    MovingInMeasure η (fun i x => u i x.val) (fun x => v x.val) := by
  have hDim : Module.finrank ℝ (E (n+2)) = (n+1)+1 := by simp [E, Nat.add_assoc]
  let B := ENNReal.ofReal ((K+‖q‖+1)^2)
  refine bessel_trace_moving_continuous n hn hDim η ξ M N hM hN hη hξ D u v hu hv B
    ENNReal.ofReal_ne_top ?_ ?_
  · simp_rw [bessel_trace_sphere_value_error (p _) q _ _ (hU _) hV]
    have H := hClose.sub_const (sphereValueL2 n q.val)
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (H.norm.pow 2)
  · intro i
    obtain ⟨f,hf,hLim,hEn⟩ := bessel_trace_actual_sphere_jet_approx (p i-q)
      (fun x => u i x-v x) ((hu i).sub hv) (bessel_trace_sphere_value_difference _ _ _ _ (hU i) hV)
    refine ⟨f,hf,hLim,fun j => (hEn j).trans ?_⟩
    have hNo := (norm_sub_le (p i) q).trans (add_le_add_left (hp i) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) 2)

end YauGap.Spectral
