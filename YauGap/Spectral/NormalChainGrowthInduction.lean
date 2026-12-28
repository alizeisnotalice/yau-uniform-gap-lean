module

public import YauGap.Spectral.NormalChainGrowthActual
public import YauGap.Spectral.NormalChainCampanatoContinuous

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

/-- The genuine radial measure inequality upgrades one index once its
two neighbors have the preceding growth exponent. -/
theorem normal_chain_actual_power_step
    (η : Measure S) [IsFiniteMeasure η] (ξ : Measure S) [IsFiniteMeasure ξ]
    {q : ℕ} (hq:q < n)
    (hRad : ∀  x:S,BesselTraceRadialBound η ξ n x)
    (C : ℝ) (hC:0 ≤ C)
    (hξ : ∀  x:S,∀ t:ℝ,0 < t → t ≤ 1/8 → radialCumulative (besselTraceRadialPush ξ x) t ≤ C*t^((q:ℝ)+1/2)) :
    ∃ K:ℝ,0 ≤ K ∧ ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/4 → η.real (ball x r) ≤ K*r^(q+1) := by
  let R : ℝ := 1/8
  have hR : 0 < R := by norm_num [R]
  have hs : 0 < Real.sin R := Real.sin_pos_of_pos_of_lt_pi hR (by norm_num [R];linarith [Real.pi_gt_three])
  let A := max (η.real univ/(Real.sin R)^n) (C*(Real.pi/2)^n)
  have hA:0 ≤ A := le_max_of_le_left (by positivity)
  apply normal_chain_chord_growth_of_angular η (q+1) (3*A) (by positivity)
  intro x t ht ht₁
  have h := bessel_trace_radial_power_budget η ξ n q x (hRad x)
    hR (by norm_num [R];linarith [Real.pi_gt_three]) hC (hξ x)
    t ht ht₁
  have hAt : radialCumulative (besselTraceRadialPush η x) R/(Real.sin R)^n  ≤ 
      η.real univ/(Real.sin R)^n := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
    change (besselTraceRadialPush η x).real (Iio R) ≤ _
    refine (measureReal_mono (subset_univ _)).trans_eq ?_
    rw [measureReal_def,bessel_trace_radial_push_univ,measureReal_def]
  have hMax := max_le_max hAt (le_refl (C*(Real.pi/2)^n))
  have hIntegral : 0 ≤ ∫ s in t..R,s^((q:ℝ)+1/2-(n:ℝ)) := by
    apply intervalIntegral.integral_nonneg ht₁
    intro s hs
    exact Real.rpow_nonneg (ht.le.trans hs.1) _
  refine h.trans ((mul_le_mul_of_nonneg_right hMax (by positivity)).trans ?_)
  calc
    _  ≤  A*(3*t^(q+1)) := mul_le_mul_of_nonneg_left
      (normal_chain_radius_gain n q hq ht ht₁ (by norm_num [R])) hA
    _ = _ := by ring

/-- The original finite chain induction, expressed with actual positive
weak energy measures, actual shifted scalar weak jets, and the limiting
divergence from the *two neighboring* physical pairs. -/
theorem normal_chain_actual_growth_induction
    (p : ℤ → sphereMeanZeroSpace n) (d : ℤ → ℝ)
    (η : ℤ → Measure S) [∀  j,IsFiniteMeasure (η j)]
    (hη : ∀  j  ∈  normalChainWindow n 0,
      normalChainDensity (sphereVolume n) (fun y=>‖sideGradientL2 (unitSphere n) (p j).val y‖^2)  ≤  (η j).map Subtype.val)
    (hRad : ∀  j  ∈  normalChainWindow n 1,∀ x:S,
      BesselTraceRadialBound (η j)
        (normalChainSphericalMeasure (normalChainLimitDivergence
          (normalChainFullValue (p (j+1)) (d (j+1))) (sideGradientL2 (unitSphere n) (p (j-1)).val))) n x) :
    ∀  q ≤ n,∀  j ∈ normalChainWindow n q,∃K:ℝ,0 ≤ K ∧ ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/4 → 
      (η j).real (ball x r) ≤ K*r^q := by
  intro q hq
  induction q with
  | zero =>
    intro j hj
    exact ⟨(η j).real univ,measureReal_nonneg,fun x r hr hr₁=>by
      simpa only [pow_zero,mul_one] using (measureReal_mono (μ:=η j) (subset_univ (ball x r)))⟩
  | succ q ih =>
    intro j hj
    have hq' : q < n := by omega
    obtain ⟨hjPrev,hjNext⟩ := (normal_chain_window_neighbors n q j).mp hj
    have hSubset (a b:ℕ) (hab:a ≤ b) : normalChainWindow n b⊆normalChainWindow n a := by
      intro x hx
      simp only [normalChainWindow,mem_Icc] at *
      omega
    obtain ⟨K,hK,hGK⟩ := ih (by omega) (j-1) hjPrev
    obtain ⟨L,hL,hGL⟩ := ih (by omega) (j+1) hjNext
    obtain ⟨C,hC,hFC⟩ := normal_chain_limit_full_l2_growth (p (j+1)) (d (j+1)) (η (j+1))
      (hη _ (hSubset 0 q (by omega) hjNext)) hq' L hL hGL
    obtain ⟨D,hD,hDiv⟩ := normal_chain_limit_divergence_growth (p (j-1)) (p (j+1)) (d (j+1)) q
      (η (j-1)) (hη _ (hSubset 0 q (by omega) hjPrev)) K C hK hC hGK hFC
    let : IsFiniteMeasure (normalChainLimitDivergence (normalChainFullValue (p (j+1)) (d (j+1)))
      (sideGradientL2 (unitSphere n) (p (j-1)).val)) := normal_chain_limit_divergence_finite _ _
    exact normal_chain_actual_power_step _ _ hq' (hRad _ (hSubset 1 (q+1) (by omega) hj)) D hD hDiv

/-- Actual terminal continuous full-value representative (not an
ambient almost-everywhere representative asserted to equal a trace). -/
theorem normal_chain_actual_continuous_limit
    (p : sphereMeanZeroSpace n) (d:ℝ) (η : Measure S) [IsFiniteMeasure η]
    (hη : normalChainDensity (sphereVolume n)
      (fun y=>‖sideGradientL2 (unitSphere n) p.val y‖^2)  ≤  η.map Subtype.val)
    (K : ℝ) (hK:0 ≤ K)
    (hG : ∀  x:S,∀ r:ℝ,0 < r → r ≤ 1/4 → η.real (ball x r) ≤ K*r^n) :
    ∃ W : E (n+2) → ℝ,Continuous W ∧
      (W=ᵐ[sphereVolume n] normalChainFullValue p d) := by
  obtain ⟨c,U,hc,hU,hV⟩ := normal_chain_sphereVolume_bounds n
  let D := 16*(2:ℝ)^(2*(n+1))*K*(2:ℝ)^n
  let f : S → ℝ := fun y=>normalChainFullValue p d y.val
  let : IsUnifLocDoublingMeasure (normalChainSphereVolume n) := normal_chain_sphereVolume_doubling n
  have hOsc (x:S) (r:ℝ) (hr:0 < r) (hr₁:r ≤ 1/8) :
      Poincare.errorSq (normalChainSphereVolume n) (ball x r) f (normalChainMean (normalChainSphereVolume n) f x r) ≤ D*r^(n+2) := by
    have h := normal_chain_sphere_full_oscillation p d η hη x hr (hr₁.trans (by norm_num))
    refine h.trans ?_
    calc
      _  ≤  (16*(2:ℝ)^(2*(n+1)))*r^2*(K*(2*r)^n) :=
        mul_le_mul_of_nonneg_left (hG x _ (by positivity) (by linarith)) (by positivity)
      _ = _ := by dsimp [D];rw [mul_pow,pow_add];ring
  obtain ⟨W,hW,hAE,_⟩ := normal_chain_campanato_continuous (normalChainSphereVolume n) f
    (normal_chain_sphereValue_subtype_memLp p d) n c U D hc hU.le (by dsimp [D];positivity) hV hOsc
  let W' : C(S,ℝ) := ⟨W,hW⟩
  obtain ⟨V,hExt⟩ := W'.exists_restrict_eq isClosed_sphere
  refine ⟨V,V.continuous,?_⟩
  rw [← normal_chain_sphereVolume_map n]
  have he : ∀ᵐ y ∂normalChainSphereVolume n, V y.val = normalChainFullValue p d y.val :=
    hAE.mono fun y hy => (ContinuousMap.congr_fun hExt y).trans hy
  apply (ae_map_iff measurable_subtypeVal.aemeasurable
    (measurableSet_eq_fun V.continuous.measurable (Lp.stronglyMeasurable (normalChainFullValue p d)).measurable)).mpr
  exact he

end YauGap.Spectral
