module

public import YauGap.Sampling.LocalSphereCompactTest
public import YauGap.Sampling.VolumeSphereGrowth
public import YauGap.Hodge.GradientJetEstimate

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

theorem integral_roundLaplacian_zero (φ : E (n+2)→ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ y,roundLaplacian φ y ∂sphereVolume n)=0 := by
  let W:=radialTangentField (gradient φ)
  have hW (q : E (n+2)) (hq : q≠0) : ContDiffAt ℝ ∞ W q :=
    contDiffAt_radialTangentField hq (contDiffAt_sphereGradient_of_contDiffAt hφ.contDiffAt)
  have hTan (q : E (n+2)) (_ : ‖q‖=1) : ⟪q,W q⟫_ℝ=0 :=
    inner_radialTangentField_position (gradient φ) q
  have h := integral_sphereDivergence_eq_zero_of_punctured hW hTan
  rw [sphereVolume_eq_hausdorff_restrict]
  refine Eq.trans ?_ h
  apply setIntegral_congr_fun isClosed_sphere.measurableSet
  intro y hy
  exact (sphereDivergence_radialGradient hφ (mem_sphere_zero_iff_norm.mp hy)).symm

theorem integrable_localSphereAnnulusTest (p : E (n+2)) {a b : ℝ}
    (ha : 0<a) (hab : a<b) (hb : b<4) :
    Integrable (localSphereAnnulusTest n p a b) (sphereVolume n) := by
  have hC : Continuous (localSphereAnnulusTest n p a b) :=
    (contDiff_localRadialAnnulusDensity n ha hab hb).continuous.comp
      (contDiff_localChordCoordinate p).continuous
  exact hC.continuousOn.integrableOn_of_subset_isCompact (isCompact_unitSphere n)
    (isCompact_unitSphere n).measurableSet Subset.rfl
    (by simpa [sphereVolume,Absorption.sphereMeasure] using (finite_sphereVolume n).measure_univ_lt_top.ne)

theorem localSphereAnnulusTest_nonneg (p : E (n+2)) {a b : ℝ} (hab : a<b) (y : E (n+2)) :
    0≤localSphereAnnulusTest n p a b y :=
  localRadialAnnulusDensity_nonneg n hab _

/-- Disjoint-scale annular averaging densities have exactly the same
mass for the actual unnormalized Hausdorff sphere volume, by global
smooth Stokes, with no appeal to a formal radial integration rule. -/
theorem localSphereAnnulus_mass_eq_disjoint (p : E (n+2)) (hp : ‖p‖=1)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) :
    (∫ y,localSphereAnnulusTest n p a b y ∂sphereVolume n)=
      ∫ y,localSphereAnnulusTest n p c d y ∂sphereVolume n := by
  have hLap := integral_roundLaplacian_zero _ (localSphereGreenTest_contDiff p ha hab hbc hcd hd)
  have he : (∫ y,roundLaplacian (localSphereGreenTest n p a b c d) y ∂sphereVolume n)=
      ∫ y,localSphereAnnulusTest n p c d y-localSphereAnnulusTest n p a b y ∂sphereVolume n := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2))))
      (isCompact_unitSphere n).measurableSet] with y hy
    exact localSphereGreenTest_roundLaplacian p y hp hy ha hab hbc hcd hd
  rw [he,integral_sub
    (integrable_localSphereAnnulusTest p (by linarith) hcd hd)
    (integrable_localSphereAnnulusTest p ha hab (by linarith))] at hLap
  linarith

theorem localSphereAnnulus_mass_eq (p : E (n+2)) (hp : ‖p‖=1)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hb : b<4)
    (hc : 0<c) (hcd : c<d) (hd : d<4) :
    (∫ y,localSphereAnnulusTest n p a b y ∂sphereVolume n)=
      ∫ y,localSphereAnnulusTest n p c d y ∂sphereVolume n := by
  let l:=min a c/3
  have hl : 0<l := by dsimp [l]; positivity
  have hla : 2*l≤a := by dsimp [l]; linarith [min_le_left a c]
  have hlc : 2*l≤c := by dsimp [l]; linarith [min_le_right a c]
  exact (localSphereAnnulus_mass_eq_disjoint p hp hl (by linarith) hla hab hb).symm.trans
    (localSphereAnnulus_mass_eq_disjoint p hp hl (by linarith) hlc hcd hd)

theorem localSphereAnnulus_integral_congr_nonneg
    (p : E (n+2)) (hp : ‖p‖=1) {a b δ : ℝ}
    (hab : a<b) (hδ : b<δ^2) (hδ0 : 0<δ)
    (Z : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n))
    {q : ℝ} (hq : ∀ x∈unitSphere n,x∈ball p δ → q≤Z x)
    (ha : 0<a) (hb : b<4) :
    q*(∫ y,localSphereAnnulusTest n p a b y ∂sphereVolume n)≤
      ∫ y,Z y*localSphereAnnulusTest n p a b y ∂sphereVolume n := by
  let k:=localSphereAnnulusTest n p a b
  have hK := (contDiff_localRadialAnnulusDensity n ha hab hb).continuous.comp
      (contDiff_localChordCoordinate p).continuous
  have hInt : Integrable (fun y=> Z y*k y) (sphereVolume n) := by
    exact (hZ.mul hK.continuousOn).integrableOn_of_subset_isCompact (isCompact_unitSphere n)
      (isCompact_unitSphere n).measurableSet Subset.rfl (by
        simpa [sphereVolume,Absorption.sphereMeasure] using (finite_sphereVolume n).measure_univ_lt_top.ne)
  rw [←integral_const_mul]
  apply integral_mono_ae ((integrable_localSphereAnnulusTest p ha hab hb).const_mul _) hInt
  filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2))))
    (isCompact_unitSphere n).measurableSet] with y hy
  by_cases hk : localChordCoordinate p y≤b
  · have hdist : dist y p^2<δ^2 := by
      rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm] at hk
      exact hk.trans_lt hδ
    exact mul_le_mul_of_nonneg_right (hq y hy (mem_ball.mpr (by nlinarith [dist_nonneg (x:=y) (y:=p)])))
      (localSphereAnnulusTest_nonneg p hab y)
  · have h0 : k y=0 := localRadialAnnulusDensity_zero_off n hab (Or.inr (lt_of_not_ge hk))
    change q*k y≤Z y*k y
    rw [h0,mul_zero,mul_zero]

end YauGap.Sampling
