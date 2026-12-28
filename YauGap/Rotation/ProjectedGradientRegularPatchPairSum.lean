module
public import YauGap.Rotation.ProjectedGradientRegularActualPatch
public import YauGap.Rotation.AngularScaleGeometryTraceCover

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory MeasureTheory.Measure Metric Set Function Finset
namespace YauGap.Rotation

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- Summation over actual enlarged patches is performed at a single
radius before dyadic summation. This is essential for the compensated
H estimate: a sum of independently chosen patch suprema is not used. -/
theorem projectedRegular_normalPair_patch_sum {ι:Type*}(I:Finset ι)
    (μ:Measure X)[SFinite μ](S Q:ι→Set X)(U:Set X)(hU:MeasurableSet U)
    (hS:∀i∈I,MeasurableSet (S i))(hSU:∀i∈I,S i⊆U)(hQU:∀i∈I,Q i⊆U)
    (N:ℕ)(hCount:∀x,(I.filter (fun i=>x∈S i)).card≤N)
    (n:ℕ)(θ:X→X→ℝ≥0∞)(hθ:Measurable (Function.uncurry θ))(r:ℝ):
    (∑i∈I,projectedRegular_normalPair (μ.restrict (Q i)) (μ.restrict (S i)) n θ r)≤
      (N:ℝ≥0∞)*projectedRegular_normalPair (μ.restrict U) (μ.restrict U) n θ r:=by
  let F(x:X):ℝ≥0∞:=∫⁻y,(ball x r).indicator (fun y=>θ x y^2) y∂μ.restrict U
  have hF:Measurable F:=projectedRegular_pairMass_row_measurable (μ.restrict U) θ hθ r
  unfold projectedRegular_normalPair projectedRegular_pairMass
  rw [←Finset.mul_sum,mul_left_comm]
  apply mul_le_mul_right
  calc
    _≤∑i∈I,∫⁻x in S i,F x∂μ:=by
      apply Finset.sum_le_sum
      intro i hi
      exact lintegral_mono (fun x=>lintegral_mono' (Measure.restrict_mono (hQU i hi) le_rfl) le_rfl)
    _≤_:=angularScale_trace_overlap_lintegral μ I S U hU hS hSU N hCount F hF

theorem projectedRegular_weightedPair_patch_sum {ι:Type*}(I:Finset ι)
    (μ:Measure X)[SFinite μ](S Q:ι→Set X)(U:Set X)(hU:MeasurableSet U)
    (hS:∀i∈I,MeasurableSet (S i))(hSU:∀i∈I,S i⊆U)(hQU:∀i∈I,Q i⊆U)
    (N:ℕ)(hCount:∀x,(I.filter (fun i=>x∈S i)).card≤N)
    (n:ℕ)(θ:X→X→ℝ≥0∞)(hθ:Measurable (Function.uncurry θ)){r B:ℝ}(hr:0<r)(hB:0≤B)
    (hPair:∀s,0<s→s≤r→projectedRegular_normalPair (μ.restrict U) (μ.restrict U) n θ s≤ENNReal.ofReal B):
    (∑i∈I,projectedRegular_weightedPair (μ.restrict (Q i)) (μ.restrict (S i)) n θ r)≤
      (N:ℝ≥0∞)*ENNReal.ofReal (3*B):=by
  unfold projectedRegular_weightedPair
  have hSwap (F:ι→ℕ→ℝ≥0∞)(I₀:Finset ι):
      (∑i∈I₀,∑'j,F i j)=(∑'j,∑i∈I₀,F i j):=by
    classical
    induction I₀ using Finset.induction_on with
    | empty=>simp
    | @insert k I₀ hk ih=>simp only [Finset.sum_insert hk];rw [ENNReal.tsum_add,ih]
  rw [hSwap]
  simp_rw [←Finset.mul_sum]
  have hGeom:(∑'j:ℕ,ENNReal.ofReal ((2/3:ℝ)^j))≤3:=by
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro k
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←ENNReal.ofReal_ofNat 3]
    exact ENNReal.ofReal_le_ofReal (by convert root_wedge_geom_sum_le (2/3) (by norm_num) (by norm_num) k using 1 <;> norm_num)
  calc
    _≤∑'j:ℕ,ENNReal.ofReal ((2/3:ℝ)^j)*((N:ℝ≥0∞)*ENNReal.ofReal B):=by
      apply ENNReal.tsum_le_tsum
      intro j
      have hs:0<rootWedgeDyadicRadius r j:=by unfold rootWedgeDyadicRadius;positivity
      exact mul_le_mul_right ((projectedRegular_normalPair_patch_sum I μ S Q U hU hS hSU hQU N hCount n θ hθ _).trans
        (mul_le_mul_right (hPair _ hs (root_wedge_dyadicRadius_le hr.le j)) _)) _
    _≤3*((N:ℝ≥0∞)*ENNReal.ofReal B):=by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left hGeom _
    _=_:=by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat] <;> ring

end YauGap.Rotation
