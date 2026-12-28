module
public import YauGap.Rotation.ProjectedGradientRegularAngularSchur

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

theorem projectedRegular_pairMass_row_measurable (μ:Measure X) [SFinite μ] (A:X→X→ℝ≥0∞)
    (hA:Measurable (Function.uncurry A)) (r:ℝ) :
    Measurable (fun x=>∫⁻ y,(ball x r).indicator (fun y=>A x y^2) y ∂μ) := by
  have hJoint : Measurable (fun p:X×X=>(ball p.1 r).indicator (fun y=>A p.1 y^2) p.2) := by
    have he : (fun p:X×X=>(ball p.1 r).indicator (fun y=>A p.1 y^2) p.2)=
        {p:X×X|dist p.2 p.1<r}.indicator (fun p=>A p.1 p.2^2):=by
      funext p
      change (ball p.1 r).indicator (fun y=>A p.1 y^2) p.2=_
      by_cases hp:dist p.2 p.1<r
      · rw [indicator_of_mem (mem_ball.mpr hp),indicator_of_mem hp]
      · rw [indicator_of_notMem (fun h=>hp (mem_ball.mp h)),indicator_of_notMem hp]
    rw [he]
    exact (hA.pow_const 2).indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  exact hJoint.lintegral_prod_right'

/-- True volume-point angular potential: the angular coefficient is always
frozen at the original surface center y; it is not moved to the averaging point.
Restricting sources to B(y,h+r) is exact by triangle inequality and the
actual support of the kernel. -/
theorem projectedRegular_angular_volume_schur (μ τ ν:Measure X) [SFinite μ][SFinite τ][SFinite ν]
    (d:ℕ) {r h κ V:ℝ} (hr:0<r) (hh:0<h) (hκ:0≤κ) (hV:0≤V)
    (hRow:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (hCol:∀y s,0<s→s≤r→ν (ball y s)≤ENNReal.ofReal (V*s^(d+1)))
    (A:X→X→ℝ≥0∞) (hA:Measurable (Function.uncurry A)) :
    (∫⁻ y,∫⁻ x in ball y h,(∫⁻ z,rootWedgeMetricTruncated d r x z*A y z ∂μ)^2 ∂ν ∂τ)≤
      12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)*projectedRegular_pairMass μ τ A (h+r) := by
  let B:=12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)
  have hPt (y:X) : (∫⁻ x in ball y h,(∫⁻ z,rootWedgeMetricTruncated d r x z*A y z∂μ)^2∂ν)≤
      B*(∫⁻ z,(ball y (h+r)).indicator (fun z=>A y z^2) z∂μ) := by
    let a: X→ℝ≥0∞:=(ball y (h+r)).indicator (A y)
    have ha:Measurable a:=(hA.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_ball
    have hEq(x:X)(hx:x∈ball y h):
      (∫⁻ z,rootWedgeMetricTruncated d r x z*A y z∂μ)=(∫⁻ z,rootWedgeMetricTruncated d r x z*a z∂μ) := by
      apply lintegral_congr
      intro z
      by_cases hz:z∈ball y (h+r)
      · simp only [a,indicator_of_mem hz]
      · have hFar:¬dist x z<r:=by
          intro hz'
          apply hz
          exact mem_ball.mpr (by linarith [dist_triangle z x y,mem_ball.mp hx,dist_comm z x])
        simp [rootWedgeMetricTruncated,hFar]
    calc
      _=(∫⁻ x in ball y h,(∫⁻ z,rootWedgeMetricTruncated d r x z*a z∂μ)^2∂ν):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [hEq x hx]
      _≤(∫⁻ x,(∫⁻ z,rootWedgeMetricTruncated d r x z*a z∂μ)^2∂ν):=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _≤12*(ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)*(∫⁻ z,a z^2∂μ)):=
        root_wedge_truncated_derivative_schur μ ν d hr hκ hV hRow hCol a ha
      _=_:=by
        dsimp [B]
        rw [←mul_assoc]
        congr 1
        apply lintegral_congr
        intro z
        by_cases hz:z∈ball y (h+r) <;> simp [a,hz]
  calc
    _≤∫⁻ y,B*(∫⁻ z,(ball y (h+r)).indicator (fun z=>A y z^2) z∂μ)∂τ:=lintegral_mono hPt
    _=B*projectedRegular_pairMass μ τ A (h+r):=by
      unfold projectedRegular_pairMass
      rw [lintegral_const_mul _ (projectedRegular_pairMass_row_measurable μ A hA (h+r))]

theorem projectedRegular_ball_overlap_lintegral (τ ν:Measure X) [SFinite τ][SFinite ν]
    (f:X→ℝ≥0∞) (hf:Measurable f) (h:ℝ) (B:ℝ≥0∞) (hRow:∀x,τ (ball x h)≤B) :
    (∫⁻ y,∫⁻ x in ball y h,f x∂ν∂τ)≤B*(∫⁻ x,f x∂ν) := by
  let K:=fun p:X×X=> if dist p.1 p.2<h then f p.2 else 0
  have hK:Measurable K:=(hf.comp measurable_snd).ite
    (measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const) measurable_const
  have hEq(y:X):(∫⁻ x in ball y h,f x∂ν)=∫⁻ x,K (y,x)∂ν:=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    by_cases hx:x∈ball y h
    · simp [K,indicator_of_mem hx,mem_ball.mp hx,dist_comm y x]
    · have hn:¬dist y x<h:=by simpa [dist_comm y x,mem_ball] using hx
      simp [K,indicator_of_notMem hx,hn]
  simp_rw [hEq]
  rw [lintegral_lintegral_swap hK.aemeasurable]
  calc
    _=∫⁻ x,τ (ball x h)*f x∂ν:=by
      apply lintegral_congr
      intro x
      rw [mul_comm,←lintegral_indicator_const measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y∈ball x h <;> simp [K,indicator_apply,mem_ball] at * <;> simp [hy]
    _≤∫⁻ x,B*f x∂ν:=lintegral_mono (fun x=>mul_le_mul_left (hRow x) _)
    _=B*(∫⁻ x,f x∂ν):=lintegral_const_mul _ hf

end YauGap.Rotation
