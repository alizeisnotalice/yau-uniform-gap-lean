module
public import YauGap.Rotation.ProjectedGradientRegularPatchAngle

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory MeasureTheory.Measure Metric Set Function Finset
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

theorem projectedRegular_patch_angle_budget {ι:Type*}(I:Finset ι)
    (μ:Measure X)[SFinite μ](S Q:ι→Set X)(U:Set X)(hU:MeasurableSet U)
    (hS:∀i∈I,MeasurableSet (S i))(hSU:∀i∈I,S i⊆U)(hQU:∀i∈I,Q i⊆U)
    (N:ℕ)(hCount:∀x,(I.filter (fun i=>x∈S i)).card≤N)
    (n:ℕ)(θ:X→X→ℝ≥0∞)(hθ:Measurable (Function.uncurry θ)){t B:ℝ}(ht:0<t)(hB:0≤B)
    (hPair:∀s,0<s→s≤12*t→projectedRegular_normalPair (μ.restrict U) (μ.restrict U) n θ s≤ENNReal.ofReal B):
    ∃ J:ι→ℝ,(∀i∈I,0≤J i∧
      projectedRegular_weightedPair (μ.restrict (Q i)) (μ.restrict (S i)) n θ (10*t)≤ENNReal.ofReal (J i)∧
      projectedRegular_normalPair (μ.restrict (Q i)) (μ.restrict (S i)) n θ (12*t)≤ENNReal.ofReal (J i))∧
      ∑i∈I,J i≤4*(N:ℝ)*B:=by
  let F(i:ι):ℝ≥0∞:=projectedRegular_weightedPair (μ.restrict (Q i)) (μ.restrict (S i)) n θ (10*t)
  let G(i:ι):ℝ≥0∞:=projectedRegular_normalPair (μ.restrict (Q i)) (μ.restrict (S i)) n θ (12*t)
  let J(i:ι):ℝ:=(F i+G i).toReal
  have hF:=projectedRegular_weightedPair_patch_sum I μ S Q U hU hS hSU hQU N hCount n θ hθ
    (show 0<10*t by positivity) hB (fun s hs hst=>hPair s hs (by linarith))
  have hG:= (projectedRegular_normalPair_patch_sum I μ S Q U hU hS hSU hQU N hCount n θ hθ (12*t)).trans
    (mul_le_mul_right (hPair (12*t) (by positivity) le_rfl) _)
  have hSum:(∑i∈I,(F i+G i))≤ENNReal.ofReal (4*(N:ℝ)*B):=by
    rw [Finset.sum_add_distrib]
    refine (add_le_add hF hG).trans_eq ?_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1;ring
  have hFin(i:ι)(hi:i∈I):F i+G i≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (fun j hj=>zero_le) hi).trans hSum)
  have hJ(i:ι)(hi:i∈I):ENNReal.ofReal (J i)=F i+G i:=ENNReal.ofReal_toReal (hFin i hi)
  refine ⟨J,fun i hi=>⟨ENNReal.toReal_nonneg,?_ ,?_⟩,?_⟩
  · rw [hJ i hi];exact le_add_of_nonneg_right zero_le
  · rw [hJ i hi];exact le_add_of_nonneg_left zero_le
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>ENNReal.toReal_nonneg)]
    exact (Finset.sum_congr rfl hJ).le.trans hSum

end YauGap.Rotation
