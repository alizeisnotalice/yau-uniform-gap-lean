module

public import YauGap.Spectral.BesselTraceFractionalProfile
public import YauGap.Spectral.BesselTraceWeightedProfile
public import Mathlib.Topology.TietzeExtension

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform MeasureTheory Topology

namespace YauGap.Spectral

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual fixed-atlas Hβ squared norm, using the smooth finite
partition of unity and localized Euclidean graph charts. Only the
values on the sphere enter this definition (proved below). -/
def besselTraceSphereFractionalEnergy (s:Finset (BesselTraceSphere E))
    (W:s→E→ℝ) (β:ℝ) (f:E→ℝ) : ℝ≥0∞ :=
  ∑ j:s,besselTraceProfileEnergy β
    (fun z=> (besselTraceChartProfile (j.val:E) (fun y=>W j y*f y) z:ℂ))

theorem bessel_trace_profile_sphere_congr {x:E} (hx:‖x‖=1) {f g:E→ℝ}
    (h:EqOn f g (sphere 0 1)) : besselTraceChartProfile x f=besselTraceChartProfile x g := by
  funext z
  by_cases hz : ‖z‖≤1/2
  · have hS : Sampling.sphereVolumeSmoothChart x z ∈ sphere (0:E) 1 := by
      rw [Sampling.sphereVolumeSmoothChart_eq x z (by simpa only [mem_closedBall,dist_zero_right] using hz),
        mem_sphere,dist_zero_right]
      exact Sampling.norm_sphereVolumeChart_eq_one x hx z (by linarith)
    rw [besselTraceChartProfile,besselTraceChartProfile,h hS]
  · have hOut : (besselTraceLocalCutoff x).rOut ≤ dist z 0 := by
      rw [dist_zero_right]
      exact (by norm_num:(3/8:ℝ)≤1/2).trans (le_of_not_ge hz)
    rw [besselTraceChartProfile,besselTraceChartProfile,(besselTraceLocalCutoff x).zero_of_le_dist hOut,zero_mul,zero_mul]

theorem bessel_trace_sphere_fractional_energy_congr (s:Finset (BesselTraceSphere E))
    (W:s→E→ℝ) (β:ℝ) {f g:E→ℝ} (h:EqOn f g (sphere 0 1)) :
    besselTraceSphereFractionalEnergy s W β f = besselTraceSphereFractionalEnergy s W β g := by
  unfold besselTraceSphereFractionalEnergy
  apply Finset.sum_congr rfl
  intro j _
  have hj : ‖(j.val:E)‖=1 := by simpa only [mem_sphere,dist_zero_right] using j.val.property
  rw [bessel_trace_profile_sphere_congr hj (fun y hy=>by exact congrArg (fun t=>W j y*t) (h hy) : EqOn (fun y=>W j y*f y) (fun y=>W j y*g y) (sphere 0 1))]

/-- Literal first inequality of Lemma 2.2, using a genuine fixed
finite-partition chart norm for Hβ. Holds for every continuous
pointwise representative, with no smoothness or H¹ premise. The
partition and constant are chosen before the growth measure, K, and
the function. The right side may be infinite; its finite domain is the
actual chart-defined fractional Sobolev class. -/
theorem bessel_trace_lemma22_uniform (n:ℕ) (hn:0<n)
    (hDim:Module.finrank ℝ E=(n+1)+1) {β:ℝ} (hβ₀:1/2<β) (hβ₁:β<1) :
    ∃ (s:Finset (BesselTraceSphere E)) (W:s→E→ℝ) (C:ℝ≥0∞),
      C≠⊤ ∧ (univ:Set (BesselTraceSphere E)) ⊆ ⋃ x∈s, ball x (1/4) ∧
      (∀ j,ContDiff ℝ ∞ (W j)) ∧ (∀ j,HasCompactSupport (W j)) ∧
      (∀ j x,0≤W j x ∧ W j x≤1) ∧
      (∀ (j:s) (x:BesselTraceSphere E),W j x=besselTraceAtlasWeight s j x) ∧
      ∀ (η:Measure (BesselTraceSphere E)) (K:ℝ),0 ≤ K →
        (∀ x r,0 < r → r ≤ 1 → η (ball x r)≤ENNReal.ofReal (K*r^n)) →
        ∀ f:E→ℝ,Continuous f →
          (∫⁻ x,ENNReal.ofReal (‖f (x:E)‖^2) ∂η)≤
          C * ENNReal.ofReal K * besselTraceSphereFractionalEnergy s W β f := by
  classical
  obtain ⟨s,hs⟩ := bessel_trace_atlas_finite (F:=E)
  have hWeights (j:s) := bessel_trace_atlas_weight_extension s hs j
  choose W hW hWs hW₀ hWeq using hWeights
  have hLocal (j:s) := bessel_trace_chart_fractional (BesselTraceDisk j.val) (isCompact_closedBall _ _)
    (besselTraceAtlasMap j.val) (bessel_trace_atlas_embedding j.val) 2 (by norm_num)
    (fun z x=>(bessel_trace_atlas_lipschitz j.val).dist_le_mul z x)
    n hn (bessel_trace_atlas_dimension j.val n hDim) hβ₀ hβ₁
  choose C hC hTrace using hLocal
  let T := (Fintype.card s:ℝ≥0∞)*∑j,C j
  have hT : T≠⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr (fun j _=>hC j))
  refine ⟨s,W,T,hT,hs,hW,hWs,hW₀,hWeq,fun η K hK hη f hf=>?_⟩
  let u (j:s) (x:BesselTraceSphere E) := besselTraceAtlasWeight s j x*f x
  have hU (j:s) : Measurable (u j) :=
    (bessel_trace_atlas_weight_continuous s hs j).measurable.mul (hf.comp continuous_subtypeVal).measurable
  have hSum (x:BesselTraceSphere E) : (∑j,u j x)=f x := by
    simp only [u,←Finset.sum_mul,bessel_trace_atlas_weight_sum s hs x,one_mul]
  let G (j:s) (z:((ℝ ∙ (j.val:E))ᗮ : Submodule ℝ E)) : ℂ :=
    besselTraceChartProfile (j.val:E) (fun y=>W j y*f y) z
  have hG (j:s) : Continuous (G j) := Complex.continuous_ofReal.comp (bessel_trace_chart_profile_continuous _ ((hW j).continuous.mul hf))
  have hGs (j:s) : HasCompactSupport (G j) := by
    have h := bessel_trace_chart_profile_compact (j.val:E) (fun y=>W j y*f y)
    apply h.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro z hz h0
    apply hz
    simp only [G,h0,Complex.ofReal_zero]
  have hRep (j:s) (z:BesselTraceDisk j.val) : u j (besselTraceAtlasMap j.val z)=(G j z).re := by
    change besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z)*f (besselTraceAtlasMap j.val z:E)=
      (Complex.ofReal (besselTraceLocalCutoff (j.val:E) z *
        (W j (Sampling.sphereVolumeSmoothChart (j.val:E) z)*f (Sampling.sphereVolumeSmoothChart (j.val:E) z)))).re
    rw [Complex.ofReal_re,(besselTraceLocalCutoff (j.val:E)).one_of_mem_closedBall z.property,one_mul,
      Sampling.sphereVolumeSmoothChart_eq _ _ (closedBall_subset_closedBall (by norm_num:(1/4:ℝ)≤1/2) z.property)]
    change _=W j (besselTraceAtlasMap j.val z:E)*f (besselTraceAtlasMap j.val z:E)
    rw [hWeq j]
  have hBound (j:s) : (∫⁻ x,ENNReal.ofReal (‖u j x‖^2) ∂η)≤C j*ENNReal.ofReal K*besselTraceProfileEnergy β (G j) := by
    rw [bessel_trace_chart_lintegral _ (bessel_trace_atlas_embedding j.val) η _
      ((hU j).norm.pow_const _).ennreal_ofReal (fun x hx=>by
        simp only [u,bessel_trace_atlas_weight_zero s j x hx,zero_mul,norm_zero,
          zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero])]
    simp_rw [hRep]
    exact hTrace j η K hK hη (G j) (hG j) (hGs j)
  simp_rw [←hSum]
  exact bessel_trace_finite_sum η u hU (ENNReal.ofReal K) C (fun j=>besselTraceProfileEnergy β (G j)) hBound

/-- Every continuous sphere representative has an ambient continuous
extension. Consequently the preceding estimate, with the norm
independent of that extension, covers arbitrary continuous functions
on the sphere, not just a restricted ambient family. -/
theorem bessel_trace_extend_sphere_continuous (f:BesselTraceSphere E→ℝ) (hf:Continuous f) :
    ∃ F:E→ℝ,Continuous F ∧ ∀ x:BesselTraceSphere E,F x=f x := by
  let g : C(BesselTraceSphere E,ℝ) := ⟨f,hf⟩
  obtain ⟨F,hF⟩ := g.exists_restrict_eq isClosed_sphere
  exact ⟨F,F.continuous,fun x=>congrArg (fun F:C(BesselTraceSphere E,ℝ)=>F x) hF⟩

end YauGap.Spectral
