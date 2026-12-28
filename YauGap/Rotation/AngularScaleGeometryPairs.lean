module
public import YauGap.Rotation.AngularScaleGeometryLower

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

/-- The actual normalized edge kernel is uniformly positive at a fixed
inner fraction. This bounds the geodesic pair at s by the edge-weighted
pair at exactly 2s, with the source's dimension-only coefficient. -/
theorem angularScale_geoPair_le_edge (η:Measure S) [SFinite η] (A:S→ℝ) (N:S→V)
    (hA:Measurable A) (hN:Measurable N) {s:ℝ} (hs:0<s) :
    angularScaleGeoPair η A N s≤
      ENNReal.ofReal (((1/4:ℝ)^((n:ℝ)*(n+1)/4))⁻¹)*angularScaleEdgePair η A N (2*s) := by
  let k:ℝ:=(1/4:ℝ)^((n:ℝ)*(n+1)/4)
  have hk:0<k:=Real.rpow_pos_of_pos (by norm_num) _
  have hM:Measurable (fun p:S×S=>angularScaleWeight A p.1 p.2*
      ENNReal.ofReal (edgeWeight n (sphericalRotationDistance p.1 p.2/(2*s)))*
      angularScaleSineSq N p.1 p.2):=
    ((angularScaleWeight_measurable A hA).mul (angularScaleEdge_measurable n (2*s))).mul
      (angularScaleSineSq_measurable N hN)
  unfold angularScaleGeoPair angularScaleEdgePair
  rw [←lintegral_const_mul _ hM.lintegral_prod_right']
  apply lintegral_mono
  intro y
  have hY:Measurable (fun x=>angularScaleWeight A y x*
      ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/(2*s)))*
      angularScaleSineSq N y x):=hM.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator (fun x=>angularScaleWeight A y x*angularScaleSineSq N y x) x∂η)≤
    ENNReal.ofReal k⁻¹*(∫⁻ x,angularScaleWeight A y x*ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/(2*s)))*angularScaleSineSq N y x∂η)
  rw [←lintegral_const_mul _ hY]
  apply lintegral_mono
  intro x
  by_cases hx:sphericalRotationDistance y x<s
  · rw [indicator_of_mem hx]
    have hl:=edgeWeight_inner_lower n (t:=2*s) (l:=sphericalRotationDistance y x) (by positivity) (by linarith)
    have h1:(1:ℝ≥0∞)≤ENNReal.ofReal k⁻¹*ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/(2*s))):=by
      rw [←ENNReal.ofReal_one,←ENNReal.ofReal_mul (inv_nonneg.mpr hk.le)]
      exact ENNReal.ofReal_le_ofReal ((inv_mul_cancel₀ hk.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hk.le)))
    calc
      _=1*(angularScaleWeight A y x*angularScaleSineSq N y x):=by rw [one_mul]
      _≤(ENNReal.ofReal k⁻¹*ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/(2*s))))*
          (angularScaleWeight A y x*angularScaleSineSq N y x):=mul_le_mul_left h1 _
      _=_:=by ring
  · rw [indicator_of_notMem hx];exact zero_le

theorem angularScale_chordPair_le_geo (η:Measure S) (A:S→ℝ) (N:S→V) (s:ℝ) :
    angularScaleChordPair η A N s≤angularScaleGeoPair η A N (2*s) := by
  unfold angularScaleChordPair angularScaleGeoPair
  apply lintegral_mono
  intro y
  apply lintegral_mono
  intro x
  by_cases hx:x∈ball y s
  · rw [indicator_of_mem hx]
    have hl:sphericalRotationDistance y x<2*s:=by
      have hD:=rotationDistance_le_two_chord y x
      have hxy:dist (x:V) (y:V)<s:=mem_ball.mp hx
      rw [dist_comm] at hD
      linarith
    rw [indicator_of_mem hl]
  · rw [indicator_of_notMem hx];exact zero_le

/-- The concrete J(s)^2=h^{-n} times the actual restricted pair integral,
with A=1 on the smaller patch as in the manuscript. -/
def angularScaleJ_sq (η:Measure S) (P:Set S) (N:S→V) (s:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/s^n)*
    ∫⁻ y,∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator
      (fun x=>angularScaleSineSq N y x) x∂η.restrict P∂η.restrict P

theorem angularScale_J_le_weighted (η:Measure S) (P:Set S) (hP:MeasurableSet P) (A:S→ℝ) (N:S→V)
    (hUnit:∀x∈P,A x=1) (s:ℝ) :
    angularScaleJ_sq η P N s≤ENNReal.ofReal (1/s^n)*angularScaleGeoPair η A N s := by
  unfold angularScaleJ_sq angularScaleGeoPair
  apply mul_le_mul_right
  rw [←lintegral_indicator hP]
  apply lintegral_mono
  intro y
  by_cases hy:y∈P
  · rw [indicator_of_mem hy,←lintegral_indicator hP]
    apply lintegral_mono
    intro x
    by_cases hx:x∈P
    · rw [indicator_of_mem hx]
      by_cases hl:sphericalRotationDistance y x<s
      · rw [indicator_of_mem hl,indicator_of_mem hl]
        unfold angularScaleWeight
        rw [hUnit y hy,hUnit x hx,mul_one,ENNReal.ofReal_one,one_mul]
      · rw [indicator_of_notMem hl,indicator_of_notMem hl]
    · rw [indicator_of_notMem hx];exact zero_le
  · rw [indicator_of_notMem hy];exact zero_le

/-- Source equation (J), now an actual theorem of the literal sharp Haar
energy, not a separately assumed angular model. -/
theorem angularScale_J_bound (n:ℕ) (hn:2≤n) :
    ∃ δ C:ℝ,0<δ∧0<C∧∀ (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (η:Measure (RoundSphere n))[IsFiniteMeasure η] (A:RoundSphere n→ℝ) (N:RoundSphere n→LocalAmbient n),
    Measurable A→Measurable N→(∀x,0≤A x∧A x≤1)→(∀x,‖N x‖=1)→
    (∀ᵐ y:RoundSphere n ∂η,⟪y.val,N y⟫_ℝ=0)→
    ∀ {s:ℝ},0<s→2*s<δ→MeasurableSet (shortRotationBall (LocalAmbient n) (2*s))→
    ∀ P: Set (RoundSphere n),MeasurableSet P→(∀x∈P,A x=1)→
      angularScaleJ_sq η P N s≤ENNReal.ofReal (C*s)*
        ENNReal.ofReal (angularScaleSharpIntegral μ ν w (2*s) η A N) := by
  obtain ⟨δ,C,hδ,hC,hLower⟩:=angularScale_edge_lower n hn
  let k:ℝ:=(1/4:ℝ)^((n:ℝ)*(n+1)/4)
  have hk:0<k:=Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨δ,k⁻¹*C*(2:ℝ)^(n+1),hδ,by positivity,?_⟩
  intro a w hw haw μ _ _ ν _ _ η _ A N hA hN hAb hNu hTan s hs hsδ hBall P hP hUnit
  have hL:=hLower a w hw haw (μ:=μ) (ν:=ν) η A N hA hN hAb hNu hTan (by positivity : 0<2*s) hsδ hBall
  calc
    _≤ENNReal.ofReal (1/s^n)*angularScaleGeoPair η A N s:=angularScale_J_le_weighted η P hP A N hUnit s
    _≤ENNReal.ofReal (1/s^n)*(ENNReal.ofReal k⁻¹*angularScaleEdgePair η A N (2*s)):=
      mul_le_mul_right (angularScale_geoPair_le_edge η A N hA hN hs) _
    _≤ENNReal.ofReal (1/s^n)*(ENNReal.ofReal k⁻¹*(ENNReal.ofReal (C*(2*s)^(n+1))*
        ENNReal.ofReal (angularScaleSharpIntegral μ ν w (2*s) η A N))):=by
      exact mul_le_mul_right (mul_le_mul_right hL _) _
    _=_:=by
      rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      congr 1
      rw [mul_pow,pow_succ s]
      field_simp [hs.ne'] <;> ring

end YauGap.Rotation
