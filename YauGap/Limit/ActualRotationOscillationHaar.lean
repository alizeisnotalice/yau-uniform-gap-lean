module
public import YauGap.Limit.ActualRotationOscillationBadSet
public import YauGap.Rotation.ProjectedGradientDistanceDensity
public import YauGap.Rotation.RootWedgeRadialAnnulus

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency
open MeasureTheory.Measure

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

/-- A genuine short rotation has positive dimensionally uniform
probability to fall in any fixed relative small ball whose center is
within t/8 in chord distance of the initial sphere point. This uses
the actual scalar Haar density, not an assumed rotation law. -/
theorem actual_shortHaar_nearBall_lower (hn:2≤n):
    ∃δ c:ℝ,0<δ∧0<c∧
      ∀{μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
        (y u:S){t α:ℝ},0<t→t<δ→0<α→α≤1/8→dist (y:V) (u:V)≤t/8→
        MeasurableSet (shortRotationBall V t)→μ (shortRotationBall V t)≠0→
        ENNReal.ofReal (c*α^(n+1))≤
          (shortHaarProbability μ t).map (rotationEvaluation y) (projectedGradientBall u (α*t)):=by
  obtain ⟨δ,cK,CK,cA,CA,hδ,hcK,hCK,hcA,hCA,hcomp⟩:=sphericalShortHaarKernel_comparison n hn
  obtain ⟨a,ha,hVol⟩:=projectedGradientBall_probability_lower (n:=n)
  let k:=cK*(1/4:ℝ)^((n:ℝ)*(n+1)/4)
  have hk:0<k:=by unfold k;positivity
  refine ⟨min δ 1,k*a,lt_min hδ zero_lt_one,mul_pos hk ha,?_⟩
  intro μ _ _ _ y u t α ht htδ hα hα8 hyu hB hBt
  let ν:=compactHaarProbability (orthogonalStabilizer (y:V))
  obtain ⟨v,hv,hyv⟩:=exists_referenceSphericalTangent n
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) y
  let K:=sphericalShortHaarKernel μ ν v t
  let U:=projectedGradientBall u (α*t)
  have hU:MeasurableSet U:=projectedGradientBall_measurable u _
  have hKernel (z:S)(hz:z∈U):k/t^(n+1)≤K z:=by
    have hAngle:sphericalRotationDistance u z<α*t:=hz
    have hChord:dist (u:V) (z:V)≤sphericalRotationDistance u z:=by
      change dist u z≤sphericalRotationDistance u z
      rw[dist_comm]
      exact root_wedge_chord_le_angle z u
    have hDist:dist (y:V) (z:V)≤t/4:=by
      have h:=dist_triangle (y:V) (u:V) (z:V)
      nlinarith[mul_le_mul_of_nonneg_right hα8 ht.le]
    have ha':sphericalRotationDistance y z≤3*t/4:=by
      linarith[rotationDistance_le_two_chord y z]
    have hWeight:=edgeWeight_inner_lower n ht ha'
    have hc' := (hcomp (μ := μ) (ν := ν) (EuclideanSpace.basisFun (Fin (n+2)) ℝ) y z hv hyv ht (htδ.trans_le (min_le_left _ _))).1
    have hh:k/t^(n+1)≤cK*(edgeWeight n (sphericalRotationDistance y z/t)/t^(n+1)):=by
      unfold k
      rw[mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hWeight (by positivity)) hcK.le
    exact hh.trans hc'
  have hPos:0<α*t:=mul_pos hα ht
  have hSmall:α*t≤1:=by
    have h:=mul_le_mul_of_nonneg_right hα8 ht.le
    linarith[htδ.le.trans (min_le_right _ _)]
  have hVol':ENNReal.ofReal (a*(α*t)^(n+1))≤ρ U:=hVol u _ hPos hSmall
  rw[shortHaarProbability_map y hv hyv (ν:=ν) hB hBt,withDensity_apply _ hU]
  change ENNReal.ofReal (k*a*α^(n+1))≤∫⁻ z in U,ENNReal.ofReal (K z)∂ρ
  calc
    _=ENNReal.ofReal (k/t^(n+1))*ENNReal.ofReal (a*(α*t)^(n+1)):=by
      rw[←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw[mul_pow]
      field_simp
    _≤ENNReal.ofReal (k/t^(n+1))*ρ U:=mul_le_mul' le_rfl hVol'
    _=∫⁻ _ in U,ENNReal.ofReal (k/t^(n+1))∂ρ:=by rw[setLIntegral_const]
    _≤_:=setLIntegral_mono' hU fun z hz=>ENNReal.ofReal_le_ofReal (hKernel z hz)

end YauGap.Limit
