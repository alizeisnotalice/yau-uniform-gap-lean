module

public import YauGap.Spectral.NormalChainSphereOscillation
public import YauGap.Spectral.NormalChainRadialLimit
public import YauGap.Spectral.NormalChainGrowth

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

/-- The true weak-gradient square is controlled on every ambient ball
by the mass of the same chord ball of the positive limit. -/
theorem normal_chain_gradient_ball_le
    (p : sphereMeanZeroSpace n) (η : Measure S) [IsFiniteMeasure η]
    (hη : normalChainDensity (sphereVolume n)
      (fun y=>‖sideGradientL2 (unitSphere n) p.val y‖^2)  ≤  η.map Subtype.val)
    (x : S) (r : ℝ) :
    (∫ y in ball x.val r,‖sideGradientL2 (unitSphere n) p.val y‖^2 ∂sphereVolume n)  ≤ 
      η.real (ball x r) := by
  have hg : MemLp (sideGradientL2 (unitSphere n) p.val : E (n+2) → E (n+2)) 2 (sphereVolume n) := by
    rw [← sideMeasure_unitSphere];exact Lp.memLp _
  rw [← normal_chain_density_ball_real _ _ hg.norm.integrable_sq (ae_of_all _ fun _=>sq_nonneg _) measurableSet_ball]
  rw [measureReal_def,measureReal_def,normal_chain_spherical_ball_mass]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hη _)

theorem normal_chain_limit_full_l2_growth
    (p : sphereMeanZeroSpace n) (d : ℝ) (η : Measure S) [IsFiniteMeasure η]
    (hη : normalChainDensity (sphereVolume n)
      (fun y=>‖sideGradientL2 (unitSphere n) p.val y‖^2)  ≤  η.map Subtype.val)
    {q : ℕ} (hq : q < n) (K : ℝ) (hK : 0 ≤ K)
    (hGrow : ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/4 → η.real (ball x r) ≤ K*r^q) :
    ∃ C:ℝ,0 ≤ C ∧ ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/8 → 
      (∫ y in ball x.val r,(normalChainFullValue p d y)^2 ∂sphereVolume n) ≤ C*r^(q+1) := by
  obtain ⟨a,A,ha,hA,hVol⟩ := normal_chain_sphereVolume_bounds n
  let D := 16*(2:ℝ)^(2*(n+1))*K*(2:ℝ)^q
  let f : S → ℝ := fun y=>normalChainFullValue p d y.val
  have hOsc (x:S) (r:ℝ) (hr:0 < r) (hr₁:r ≤ 1/8) :
      Poincare.errorSq (normalChainSphereVolume n) (ball x r) f (normalChainMean (normalChainSphereVolume n) f x r) ≤ D*r^(q+2) := by
    have h := normal_chain_sphere_full_oscillation p d η hη x hr (hr₁.trans (by norm_num))
    refine h.trans ?_
    calc
      _  ≤  (16*(2:ℝ)^(2*(n+1)))*r^2*(K*(2*r)^q) :=
        mul_le_mul_of_nonneg_left (hGrow x _ (by positivity) (by linarith)) (by positivity)
      _ = _ := by dsimp [D];rw [mul_pow,pow_add];ring
  obtain ⟨C,hC,hG⟩ := normal_chain_campanato_l2_growth (normalChainSphereVolume n) f
    (normal_chain_sphereValue_subtype_memLp p d) n q hq a A D ha hA.le (by dsimp [D];positivity) hVol hOsc
  refine ⟨C,hC,?_⟩
  intro x r hr hr₁
  have h := hG x r hr hr₁
  change (∫ y in ball x r,(normalChainFullValue p d y.val)^2 ∂normalChainSphereVolume n) ≤ _ at h
  rw [normal_chain_sphereVolume_ball_integral (fun y:E (n+2)=>(normalChainFullValue p d y)^2)
    ((normal_chain_full_value_memLp p d).integrable_sq.aestronglyMeasurable)] at h
  exact h

/-- Genuine neighboring-potential divergence estimate: the next scalar
and previous weak gradient contribute their two distinct powers. -/
theorem normal_chain_limit_divergence_growth
    (p p' : sphereMeanZeroSpace n) (d' : ℝ) (q : ℕ)
    (η : Measure S) [IsFiniteMeasure η]
    (hη : normalChainDensity (sphereVolume n)
      (fun y=>‖sideGradientL2 (unitSphere n) p.val y‖^2)  ≤  η.map Subtype.val)
    (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hηG : ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/4 → η.real (ball x r) ≤ K*r^q)
    (hFG : ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/8 → 
      (∫ y in ball x.val r,(normalChainFullValue p' d' y)^2 ∂sphereVolume n) ≤ L*r^(q+1)) :
    ∃ C:ℝ,0 ≤ C ∧ ∀  x:S,∀ t:ℝ,0 < t → t ≤ 1/8 → 
      radialCumulative (besselTraceRadialPush
        (normalChainSphericalMeasure (normalChainLimitDivergence (normalChainFullValue p' d')
          (sideGradientL2 (unitSphere n) p.val))) x) t ≤ C*t^((q:ℝ)+1/2) := by
  let F := normalChainFullValue p' d'
  let G := sideGradientL2 (unitSphere n) p.val
  let ξ := normalChainLimitDivergence F G
  let : IsFiniteMeasure ξ := normal_chain_limit_divergence_finite F G
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  have hf := normal_chain_full_value_memLp p' d'
  have hg : MemLp (fun y:E (n+2)=>‖G y‖) 2 (sphereVolume n) := by rw [← sideMeasure_unitSphere];exact (Lp.memLp G).norm
  refine ⟨(n:ℝ)*(Real.sqrt L*Real.sqrt K),by positivity,?_⟩
  intro x t ht ht₁
  have htπ : t ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [radialCumulative,measureReal_def,bessel_trace_radial_push_chord _ _ ht.le htπ]
  have hR : 2*Real.sin (t/2) ≤ t := by linarith [Real.sin_le (show 0 ≤ t/2 by positivity)]
  have hMap := normal_chain_spherical_measure_map ξ (normal_chain_limit_divergence_support F G)
  rw [normal_chain_spherical_ball_mass,hMap,← measureReal_def]
  refine (measureReal_mono (ball_subset_ball hR)).trans ?_
  change (normalChainDensity (sphereVolume n) (fun y=>(n:ℝ)*|F y| *‖G y‖)).real (ball x.val t) ≤ _
  rw [normal_chain_density_ball_real _ _ (normal_chain_limit_divergence_integrable F G)
      (ae_of_all _ fun _=>by positivity) measurableSet_ball]
  have h₂ := normal_chain_gradient_ball_le p η hη x t
  have hp := normal_chain_local_product_growth ((sphereVolume n).restrict (ball x.val t))
    F (fun y=>‖G y‖) (hf.mono_measure Measure.restrict_le_self) (hg.mono_measure Measure.restrict_le_self)
    q ht hL hK (hFG x t ht ht₁) (h₂.trans (hηG x t ht (ht₁.trans (by norm_num))))
  have he : (∫ y in ball x.val t,(n:ℝ)*|F y| *‖G y‖ ∂sphereVolume n) =
      (n:ℝ)*(∫ y in ball x.val t,|F y*‖G y‖| ∂sphereVolume n) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      change (n:ℝ)*|F y| *‖G y‖=(n:ℝ)*|F y*‖G y‖|
      rw [abs_mul,abs_of_nonneg (norm_nonneg _)];ring
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Conversion from the new angular power to chord balls. The large
radii use the actual finite total mass, not another local hypothesis. -/
theorem normal_chain_chord_growth_of_angular (η : Measure S) [IsFiniteMeasure η]
    (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀  x:S,∀ t:ℝ,0 < t → t ≤ 1/8 → radialCumulative (besselTraceRadialPush η x) t ≤ C*t^k) :
    ∃ L:ℝ,0 ≤ L ∧ ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/4 → η.real (ball x r) ≤ L*r^k := by
  let L := C*(2:ℝ)^k+η.real univ*(16:ℝ)^k
  have hL : 0 ≤ L := by dsimp [L];positivity
  refine ⟨L,hL,?_⟩
  intro x r hr hr₁
  by_cases hs:r ≤ 1/16
  · have hR : r ≤ 2*Real.sin ((2*r)/2) := by
      have hsin := Real.mul_le_sin (show 0 ≤ r by positivity) (show r ≤ Real.pi/2 by linarith [Real.pi_gt_three])
      have hp : 1  ≤  4/Real.pi := by
        rw [le_div_iff₀ Real.pi_pos];linarith [Real.pi_lt_four]
      rw [show 2*r/2=r by ring]
      calc
        r = 1*r := by ring
        _  ≤  (4/Real.pi)*r := mul_le_mul_of_nonneg_right hp hr.le
        _  ≤  _ := by rw [show (4/Real.pi)*r=2*((2/Real.pi)*r) by ring];exact mul_le_mul_of_nonneg_left hsin (by norm_num)
    have hMass := measureReal_mono (μ:=η) (ball_subset_ball hR)
    have hG := h x (2*r) (by positivity) (by linarith)
    rw [radialCumulative,measureReal_def,bessel_trace_radial_push_chord _ _ (by positivity) (by linarith [Real.pi_gt_three]),← measureReal_def] at hG
    refine hMass.trans (hG.trans ?_)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (pow_nonneg hr.le _)
  · have hP : 1 ≤ (16*r)^k := one_le_pow₀ (by linarith)
    calc
      _  ≤  η.real univ := measureReal_mono (subset_univ _)
      _  ≤  η.real univ*(16*r)^k := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (measureReal_nonneg)
      _  ≤  L*r^k := by
        rw [mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hr.le _)

end YauGap.Spectral
