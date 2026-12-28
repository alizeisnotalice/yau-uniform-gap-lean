module

public import YauGap.Spectral.BesselTraceFullSobolev
public import YauGap.Spectral.BesselTraceLiteralAtlas

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Harmonic YauGap.Limit YauGap.Geometry

namespace YauGap.Spectral

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The original unsimplified radial tensor identity implies the
actual scalar radial test inequality; the latter is also stable
under the physical normal-chain weak limits. -/
theorem bessel_trace_radial_bound_of_distribution
    (η ξ:Measure (BesselTraceSphere F)) [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (n:ℕ) (x:BesselTraceSphere F) (D:BesselTraceRadialDistribution η ξ n x) :
    BesselTraceRadialBound η ξ n x := by
  intro b hb hs hB
  let ν := besselTraceRadialPush η x
  let ζ := besselTraceRadialPush ξ x
  let : IsFiniteMeasure D.directional := isFiniteMeasure_of_le _ D.directional_le
  have hs' : support b ⊆ Ioo 0 (Real.pi/2) := (subset_tsupport b).trans hs
  have hPos (t:ℝ) : 0≤b t := (hB t).1
  have hAbs (t:ℝ) : |b t|≤1 := by rw [abs_of_nonneg (hPos t)];exact (hB t).2
  have hD := normal_chain_radial_signed_divergence_bound ζ D.divergence D.divergence_le
    (bessel_trace_radial_push_nonnegative ξ x) b hb.continuous hPos hs' 1 zero_le_one hAbs
  have hI : Integrable (fun t=>Real.sin t*b t) ν := by
    apply (integrable_const (1:ℝ)).mono' (Real.continuous_sin.mul hb.continuous).aestronglyMeasurable
    refine ae_of_all _ fun t=>?_
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one t) (abs_nonneg _) (hAbs t)
  have hNonneg (t:ℝ) : 0≤Real.sin t*b t := by
    by_cases h:b t=0
    · simp [h]
    · have ht := hs' (show t∈support b from h)
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2,Real.pi_pos])) (hPos t)
  have hMon := integral_mono_measure D.directional_le (ae_of_all _ hNonneg) hI
  have hEq := D.test_eq b hb hs
  have hD' := (neg_le_abs _).trans hD
  linarith only [hMon,hEq,hD']

variable {n:ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

/-- Literal second assertion with the actual tangent tensor densities
and ordinary distributional divergence tests. The tensor positivity,
trace n, and dominating divergence measure are precisely the original
hypotheses behind the radial mass comparison. No growth assumption
on the moving input measures is added. -/
theorem bessel_trace_lemma22_moving_tensor (hn:0<n)
    {ι:Type*} [Fintype ι] (e:OrthonormalBasis ι ℝ (E (n+2)))
    (η ξ:ℕ→Measure S) [∀i,IsFiniteMeasure (η i)] [∀i,IsFiniteMeasure (ξ i)]
    (M N:ℝ) (hM:0≤M) (hN:0≤N)
    (hη:∀i,η i univ≤ENNReal.ofReal M) (hξ:∀i,ξ i univ≤ENNReal.ofReal N)
    (C:ℕ→S→E (n+2)→L[ℝ] E (n+2)) (D:ℕ→S→E (n+2))
    (hC:∀i,Measurable (C i)) (hD:∀i,Measurable (D i))
    (hTan:∀i (y:S) w,⟪(y:E (n+2)),C i y w⟫_ℝ=0)
    (hB:∀i y w,0≤⟪w,C i y w⟫_ℝ ∧ ⟪w,C i y w⟫_ℝ≤‖w‖^2)
    (hTr:∀i y,(∑ j,⟪e j,C i y (e j)⟫_ℝ)=n)
    (hDb:∀i y,‖D i y‖≤1)
    (hDiv:∀i (Y:E (n+2)→E (n+2)),ContDiff ℝ ∞ Y→
      (∀ y:S,⟪Y (y:E (n+2)),(y:E (n+2))⟫_ℝ=0)→
      (∫y,∑j,⟪(fderiv ℝ Y (y:E (n+2))) (Geometry.roundProjection (y:E (n+2)) (e j)),
        C i y (e j)⟫_ℝ ∂η i)= -(∫y,⟪Y (y:E (n+2)),D i y⟫_ℝ ∂ξ i))
    (p:ℕ→fullSphereSobolev n) (u:ℕ→E (n+2)→ℝ) (v:E (n+2)→ℝ)
    (hu:∀i,Continuous (u i)) (hv:Continuous v)
    (hU:∀i,(sphereValueL2 n (p i).val:E (n+2)→ℝ)=ᵐ[sphereVolume n] u i)
    (K:ℝ) (hK:0≤K) (hp:∀i,‖p i‖≤K)
    (hClose:Tendsto (fun i=>sphereTraceSquaredDistance n (u i) v) atTop (𝓝 0)) :
    MovingInMeasure η (fun i x=>u i x.val) (fun x=>v x.val) := by
  refine bessel_trace_lemma22_moving hn η ξ M N hM hN hη hξ (fun i x=>?_) p u v hu hv hU K hK hp hClose
  exact bessel_trace_radial_bound_of_distribution (η i) (ξ i) n x
    (besselTraceRadialOfTensor e (η i) (ξ i) n x (C i) (D i) (hC i) (hD i) (hTan i) (hB i) (hTr i) (hDb i) (hDiv i))

end YauGap.Spectral
