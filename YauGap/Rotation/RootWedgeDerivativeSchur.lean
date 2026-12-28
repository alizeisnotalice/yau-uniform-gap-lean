module
public import YauGap.Rotation.RootWedgeFullNormal

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- Schur on the actual annulus for the order n compact scalar kernel.
The two different ball dimensions produce exactly h in the squared norm. -/
theorem root_wedge_derivative_annulus_schur (μ ν:Measure X)[SFinite μ][SFinite ν]
    (d:ℕ) {h κ V C:ℝ}(hh:0<h)(hκ:0≤κ)(hV:0≤V)(hC:0≤C)
    (k:X→X→ℝ≥0∞)(hk:Measurable (Function.uncurry k))
    (hSupport:∀x y,y∉ball x h→k x y=0)
    (hK:∀x y,k x y≤ENNReal.ofReal (C/h^d))
    (hRow:∀x,μ (ball x h)≤ENNReal.ofReal (κ*h^d))
    (hCol:∀y,ν (ball y h)≤ENNReal.ofReal (V*h^(d+1)))
    (a:X→ℝ≥0∞)(ha:Measurable a) :
    (∫⁻ x,(∫⁻ y,k x y*a y∂μ)^2∂ν)≤ENNReal.ofReal (C^2*κ*V*h)*(∫⁻ y,a y^2∂μ) := by
  let D:=ENNReal.ofReal (C/h^d)
  have hR (x:X):(∫⁻ y,k x y∂μ)≤D*ENNReal.ofReal (κ*h^d):=by
    calc
      _≤∫⁻ y,(ball x h).indicator (fun _=>D) y∂μ:=by
        apply lintegral_mono
        intro y
        by_cases hy:y∈ball x h
        · simpa only [indicator_of_mem hy] using hK x y
        · simp [hSupport x y hy, indicator_of_notMem hy]
      _=D*μ (ball x h):=by rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
      _≤_:=mul_le_mul_right (hRow x) _
  have hL (y:X):(∫⁻ x,k x y∂ν)≤D*ENNReal.ofReal (V*h^(d+1)):=by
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
  rw [pow_succ]
  field_simp


end YauGap.Rotation
