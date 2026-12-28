module
public import YauGap.Rotation.RootWedgeFullNormal

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- A true restricted source measure has uniform row growth even at an
output center outside the source patch. The doubled ball uses an actual
point of the intersection; empty intersections cost zero. -/
theorem root_wedge_restricted_ball_growth (μ:Measure X)(P:Set X)(hP:MeasurableSet P)
    (r:ℝ)(B:ℝ≥0∞)(hGrowth:∀y∈P,μ (ball y (2*r))≤B) :
    ∀x,(μ.restrict P) (ball x r)≤B := by
  intro x
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases H:(ball x r∩P).Nonempty
  · obtain ⟨y,hy⟩:=H
    refine (measure_mono ?_).trans (hGrowth y hy.2)
    intro z hz
    exact mem_ball.mpr ((dist_triangle z x y).trans_lt (by
      have hyx:=mem_ball.mp hy.1
      have hzx:=mem_ball.mp hz.1
      rw [dist_comm x y]
      linarith))
  · rw [not_nonempty_iff_eq_empty.mp H,measure_empty]
    exact zero_le

/-- Schur on the actual annulus for the order 1−n compact scalar kernel.
The two different ball dimensions produce exactly h³ in the squared norm. -/
theorem root_wedge_value_annulus_schur (μ ν:Measure X)[SFinite μ][SFinite ν]
    (d:ℕ) {h κ V C:ℝ}(hh:0<h)(hκ:0≤κ)(hV:0≤V)(hC:0≤C)
    (k:X→X→ℝ≥0∞)(hk:Measurable (Function.uncurry k))
    (hSupport:∀x y,y∉ball x h→k x y=0)
    (hK:∀x y,k x y≤ENNReal.ofReal (C/h^d))
    (hRow:∀x,μ (ball x h)≤ENNReal.ofReal (κ*h^(d+1)))
    (hCol:∀y,ν (ball y h)≤ENNReal.ofReal (V*h^(d+2)))
    (a:X→ℝ≥0∞)(ha:Measurable a) :
    (∫⁻ x,(∫⁻ y,k x y*a y∂μ)^2∂ν)≤ENNReal.ofReal (C^2*κ*V*h^3)*(∫⁻ y,a y^2∂μ) := by
  let D:=ENNReal.ofReal (C/h^d)
  have hR (x:X):(∫⁻ y,k x y∂μ)≤D*ENNReal.ofReal (κ*h^(d+1)):=by
    calc
      _≤∫⁻ y,(ball x h).indicator (fun _=>D) y∂μ:=by
        apply lintegral_mono
        intro y
        by_cases hy:y∈ball x h
        · simpa only [indicator_of_mem hy] using hK x y
        · simp [hSupport x y hy, indicator_of_notMem hy]
      _=D*μ (ball x h):=by rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
      _≤_:=mul_le_mul_right (hRow x) _
  have hL (y:X):(∫⁻ x,k x y∂ν)≤D*ENNReal.ofReal (V*h^(d+2)):=by
    calc
      _≤∫⁻ x,(ball y h).indicator (fun _=>D) x∂ν:=by
        apply lintegral_mono
        intro x
        by_cases hx:x∈ball y h
        · simpa only [indicator_of_mem hx] using hK x y
        · have hy:y∉ball x h:=by simpa [mem_ball,dist_comm] using hx
          simp [hSupport x y hy, indicator_of_notMem hx]
      _=D*ν (ball y h):=by rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
      _≤_:=mul_le_mul_right (hCol y) _
  refine (root_wedge_schur_sq μ ν k hk a ha _ _ hR hL).trans_eq ?_
  congr 1
  dsimp[D]
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_succ,pow_succ,pow_succ]
  field_simp

end YauGap.Rotation
