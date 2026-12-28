module
public import YauGap.Rotation.AngularScaleGeometryGauge
public import YauGap.Rotation.ProjectedGradientRegularNormalize

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
set_option maxHeartbeats 4000000
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

def angularScaleSineSq (N:S→V) (y x:S):ℝ≥0∞ :=
  ENNReal.ofReal (1-⟪N x,directSphereTransport (y:V) (x:V) (N y)⟫_ℝ^2)

def angularScaleWeight (A:S→ℝ) (y x:S):ℝ≥0∞ :=
  ENNReal.ofReal (A y*A x)

theorem angularScaleSineSq_measurable (N:S→V) (hN:Measurable N):
    Measurable (Function.uncurry (angularScaleSineSq N)):=by
  have hR:Measurable (fun p:S×S=>directSphereTransport (p.1:V) (p.2:V) (N p.1)):=
    (directSphereTransport_joint_measurable (n:=n)).comp
      ((measurable_subtypeVal.comp measurable_fst).prodMk
        ((measurable_subtypeVal.comp measurable_snd).prodMk (hN.comp measurable_fst)))
  have hN₂:Measurable (fun p:S×S=>N p.2):=hN.comp measurable_snd
  have hDot:Measurable (fun p:S×S=>⟪N p.2,directSphereTransport (p.1:V) (p.2:V) (N p.1)⟫_ℝ):=hN₂.inner hR
  exact (measurable_const.sub (hDot.pow_const 2)).ennreal_ofReal

theorem angularScaleWeight_measurable (A:S→ℝ) (hA:Measurable A):
    Measurable (Function.uncurry (angularScaleWeight A)):=
  ((hA.comp measurable_fst).mul (hA.comp measurable_snd)).ennreal_ofReal

theorem angularScaleEdge_measurable (n:ℕ) (t:ℝ) :
    Measurable (fun p:RoundSphere n×RoundSphere n=>ENNReal.ofReal (edgeWeight n (sphericalRotationDistance p.1 p.2/t))) := by
  have hD:Continuous (fun p:RoundSphere n×RoundSphere n=>sphericalRotationDistance p.1 p.2):=
    Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))
  have hE:Continuous (edgeWeight n):=
    (Real.continuous_rpow_const (by positivity : 0≤(n:ℝ)*(n+1)/4)).comp
      ((continuous_const.sub continuous_id).max continuous_const)
  exact (hE.measurable.comp (hD.measurable.div_const t)).ennreal_ofReal

def angularScaleEdgePair (η:Measure S) (A:S→ℝ) (N:S→V) (t:ℝ):ℝ≥0∞ :=
  ∫⁻ y,∫⁻ x,angularScaleWeight A y x*ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))*
    angularScaleSineSq N y x∂η∂η

def angularScaleGeoPair (η:Measure S) (A:S→ℝ) (N:S→V) (s:ℝ):ℝ≥0∞ :=
  ∫⁻ y,∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator
    (fun x=>angularScaleWeight A y x*angularScaleSineSq N y x) x∂η∂η

def angularScaleChordPair (η:Measure S) (A:S→ℝ) (N:S→V) (s:ℝ):ℝ≥0∞ :=
  ∫⁻ y,∫⁻ x,(ball y s).indicator
    (fun x=>angularScaleWeight A y x*angularScaleSineSq N y x) x∂η∂η

theorem angularScale_edge_scalar (c q A W θ J:ℝ) (hc:0<c) (hq:0<q) (hA:0≤A) (hW:0≤W)
    (hL:c*(W/q*θ)≤J) :
    ENNReal.ofReal A*ENNReal.ofReal W*ENNReal.ofReal θ≤
      ENNReal.ofReal (c⁻¹*q)*ENNReal.ofReal (A*J) := by
  by_cases hθ:0≤θ
  · rw [←ENNReal.ofReal_mul hA,←ENNReal.ofReal_mul (mul_nonneg hA hW),←ENNReal.ofReal_mul (show 0≤c⁻¹*q by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1:=mul_le_mul_of_nonneg_right hL hq.le
    have hEq:c*(W/q*θ)*q=c*(W*θ):=by field_simp [hq.ne']
    rw [hEq] at h1
    have h2:=mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h2
    calc
      _=A*(W*θ):=by ring
      _≤A*(c⁻¹*(J*q)):=mul_le_mul_of_nonneg_left h2 hA
      _=(c⁻¹*q)*(A*J):=by ring
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hθ),mul_zero]
    exact zero_le

theorem angularScale_edge_integral_fixed (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsProbabilityMeasure ν]
    (w:V) {t c:ℝ} (ht:0<t) (hc:0<c) (hBall:MeasurableSet (shortRotationBall V t))
    (η:Measure S)[IsFiniteMeasure η] (A:S→ℝ) (N:S→V)
    (hA:Measurable A) (hN:Measurable N) (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1)
    (hLower:∀ᵐ y∂η,∀x:S,c*directAngularWeight n t y x (N x) (N y)≤jointAngularReceiver μ ν w t y x (N x) (N y)) :
    angularScaleEdgePair η A N t≤ENNReal.ofReal (c⁻¹*t^(n+1))*
        ENNReal.ofReal (angularScaleSharpIntegral μ ν w t η A N) := by
  rw [angularScaleSharpIntegral_lintegral μ ν w t hBall η A N hA hN hAb hNu]
  let D:=ENNReal.ofReal (c⁻¹*t^(n+1))
  let Q := fun p:S×S=>ENNReal.ofReal (A p.1*A p.2*jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1))
  have hJ:=angularScaleJoint_measurable μ ν w t hBall N hN
  have hQ:Measurable Q:=(((hA.comp measurable_fst).mul (hA.comp measurable_snd)).mul hJ).ennreal_ofReal
  change angularScaleEdgePair η A N t≤D*(∫⁻ y,∫⁻ x,Q (y,x)∂η∂η)
  rw [←lintegral_const_mul _ hQ.lintegral_prod_right']
  unfold angularScaleEdgePair
  apply lintegral_mono_ae
  filter_upwards [hLower] with y hy
  have hQY:Measurable (fun x=>Q (y,x)):=hQ.comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_const_mul _ hQY]
  apply lintegral_mono
  intro x
  exact angularScale_edge_scalar c (t^(n+1)) (A y*A x) (edgeWeight n (sphericalRotationDistance y x/t))
    (1-⟪N x,directSphereTransport (y:V) (x:V) (N y)⟫_ℝ^2)
    (jointAngularReceiver μ ν w t y x (N x) (N y)) hc (pow_pos ht _)
    (mul_nonneg (hAb y).1 (hAb x).1) (edgeWeight_nonneg _ _) (hy x)

/-- Literal edge-weighted angular pair lower: same A and same fixed gauge
as the sharp mixed Poisson identity; no angular upper is presumed. -/
theorem angularScale_edge_lower (n:ℕ) (hn:2≤n) :
    ∃ δ C:ℝ,0<δ∧0<C∧∀ (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (η:Measure (RoundSphere n))[IsFiniteMeasure η] (A:RoundSphere n→ℝ) (N:RoundSphere n→LocalAmbient n),
    Measurable A→Measurable N→(∀x,0≤A x∧A x≤1)→(∀x,‖N x‖=1)→
    (∀ᵐ y:RoundSphere n ∂η,⟪y.val,N y⟫_ℝ=0)→
    ∀ {t:ℝ},0<t→t<δ→MeasurableSet (shortRotationBall (LocalAmbient n) t)→
      angularScaleEdgePair η A N t≤ENNReal.ofReal (C*t^(n+1))*
        ENNReal.ofReal (angularScaleSharpIntegral μ ν w t η A N) := by
  obtain ⟨δ,c,hδ,hc,hLower⟩:=jointAngularReceiver_lower (F:=LocalAmbient n) n hn
  refine ⟨δ,c⁻¹,hδ,inv_pos.mpr hc,?_⟩
  intro a w hw haw μ _ _ ν _ _ η _ A N hA hN hAb hNu hTan t ht htδ hBall
  refine angularScale_edge_integral_fixed μ ν w ht hc hBall η A N hA hN hAb hNu ?_
  filter_upwards [hTan] with y hy
  intro x
  exact hLower (EuclideanSpace.basisFun (Fin (n+2)) ℝ) a hw haw (μ:=μ) (νa:=ν) ht htδ hBall
    y x (N x) (N y) (hNu x) (hNu y) hy

end YauGap.Rotation
