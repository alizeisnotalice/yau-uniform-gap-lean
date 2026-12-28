module

public import YauGap.Sampling.LocalSphereCapKernel
public import YauGap.Sampling.LocalPositiveHarnackAlgebra

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Separation
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

/-- The actual cap restricts the two supported measures by their
literal spherical chord ball, not by an ambient surrogate. -/
theorem localSphereCapSet_restrict (μ : Measure (E (n+2)))
    (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) (p : E (n+2)) (hp : ‖p‖=1) {R : ℝ} (hR : 0<R) :
    μ.restrict {y:E (n+2)|0<localSphereCapDistance p R y} = μ.restrict (localSphereCapSet p R) := by
  apply Measure.restrict_congr_set
  filter_upwards [hμ] with y hy
  change (0<localSphereCapDistance p R y)↔(y∈ball p R∧y∈unitSphere n)
  rw [localSphereCapDistance,sub_pos]
  rw [←localSphereCapLevel_mem p y hp hy hR]
  simp [hy]

theorem localSphereCapBoundaryMeasure_on_boundary (n : ℕ) (p : sphere (0 : E (n+2)) 1)
    [Nontrivial (localCapTangent (n:=n) p)] {R : ℝ} (hR : 0<R) (hR1 : R≤1) :
    ∀ᵐ y ∂localSphereCapBoundaryMeasure n R p,y∈localSphereCapBoundarySet p.val R := by
  have ⟨hτ,hτ1⟩:=localSphereCapLevel_range hR hR1
  filter_upwards [localSphereCapBoundaryMeasure_support n R p rfl ⟨by linarith,hτ1.le⟩] with y hy
  refine ⟨mem_sphere.mpr ?_,hy.1⟩
  have he:=localChordCoordinate_eq p.val y (mem_sphere_zero_iff_norm.mp p.property) hy.1
  rw [localChordCoordinate,volumeSquaredChord,←dist_eq_norm] at he
  have h:=hy.2
  unfold localSphereCapDistance localSphereCapLevel at h
  nlinarith [dist_nonneg (x:=y) (y:=p.val)]

theorem localSphereCapKernel_weighted_integral (n : ℕ) (hn : 2≤n)
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (p x : E (n+2)) (hp : ‖p‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (hx : x∈localSphereCapSet p R)
    (hμ : ∀ᵐ y ∂μ,y∈localSphereCapSet p R) (hAtom : μ {x}=0)
    (f : E (n+2)→ℝ) (hf : ∀ y∈unitSphere n,0≤f y)
    (hInt : Integrable (fun y=>localSphereCapGreen n R p x y*f y) μ) :
    ENNReal.ofReal (∫ y,localSphereCapGreen n R p x y*f y ∂μ)=
      localKernelAction μ (localSphereCapKernel n R p) (fun y=>ENNReal.ofReal (f y)) x := by
  have hOff : ∀ᵐ y ∂μ,y≠x := ae_iff.mpr (by simpa using hAtom)
  have hNonneg : ∀ᵐ y ∂μ,0≤localSphereCapGreen n R p x y*f y := by
    filter_upwards [hμ,hOff] with y hy hne
    exact mul_nonneg (localSphereCapGreen_nonneg n hn p x y hp hx.2 hy.2 hR hR1 hx.1 hy.1 hne.symm) (hf y hy.2)
  rw [ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  unfold localKernelAction
  apply lintegral_congr_ae
  filter_upwards [hμ] with y hy
  rw [localSphereCapKernel_eq n R p x y hx hy,mul_comm (localSphereCapGreen n R p x y),ENNReal.ofReal_mul (hf y hy.2),mul_comm]

theorem localSphereCapPoisson_weighted_integral (n : ℕ) (hn : 2≤n)
    (κ : Measure (E (n+2))) [IsFiniteMeasure κ] (p x : E (n+2)) (hp : ‖p‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (hx : x∈localSphereCapSet p R)
    (hκ : ∀ᵐ y ∂κ,y∈localSphereCapBoundarySet p R)
    (f : E (n+2)→ℝ) (hf : ∀ y∈unitSphere n,0≤f y)
    (hInt : Integrable (fun y=>localSphereCapPoisson n R p x y*f y) κ) :
    ENNReal.ofReal (∫ y,localSphereCapPoisson n R p x y*f y ∂κ)=
      localKernelAction κ (localSphereCapPoissonKernel n R p) (fun y=>ENNReal.ofReal (f y)) x := by
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hNonneg : ∀ᵐ y ∂κ,0≤localSphereCapPoisson n R p x y*f y := by
    filter_upwards [hκ] with y hy
    rw [localSphereCapPoisson_formula n hn p x y hp hx.2 hy.2 hR hR1 hx.1 hy.1]
    have h := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hx.1).le 2))
      (Real.rpow_nonneg (x:=dist x y) dist_nonneg ((n:ℝ)-1+2))
    exact mul_nonneg (mul_nonneg (by linarith) h) (hf y hy.2)
  rw [ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  unfold localKernelAction
  apply lintegral_congr_ae
  filter_upwards [hκ] with y hy
  rw [localSphereCapPoissonKernel_eq n hn hR hR1 p x y hp hx hy,mul_comm (localSphereCapPoisson n R p x y),ENNReal.ofReal_mul (hf y hy.2),mul_comm]

end YauGap.Sampling
