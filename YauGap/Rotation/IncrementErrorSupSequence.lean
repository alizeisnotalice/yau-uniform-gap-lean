module
public import YauGap.Rotation.IncrementErrorSup

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Promote the true arbitrary-chosen-test squared error bound to a
simultaneous supremum at each moving physical radius. Selection of
half-maximizers makes no claim that a supremum is attained. The
finite family can change with i and have unbounded cardinality. -/
theorem increment_error_sup_sequence {ι:Type*}(I:ℕ→Finset ι)(r:ℕ→ι→ℝ)(σ:ℕ→ℝ)
    (hσ:∀i,0<σ i)(hr:∀i j,j∈I i → 0≤r i j){C:ℝ}(hC:0≤C)
    (M:ℕ→Set V)(c:ℕ→Round n→Bool)(Err:ℕ→ι→S→V)
    (hB:∀ᶠ i in atTop,∀j∈I i,BddAbove (incrementErrorSet (M i) (c i) (Err i j) (r i j) C))
    (hAny:∀ (b:ℕ→ι→SmoothSphereTests n)(d:ℕ→ι→ℝ)(u v:ℕ→ι→Fin (n+2)),
      (∀i j,j∈I i → IncrementComponentTest (r i j) C (b i j) (d i j)) →
      Tendsto (fun i=>(∑j∈I i,(incrementErrorValue (M i) (c i) (Err i j) (b i j) (u i j) (v i j))^2)/σ i) atTop (𝓝 0)):
    Tendsto (fun i=>(∑j∈I i,(incrementErrorSup (M i) (c i) (Err i j) (r i j) C)^2)/σ i) atTop (𝓝 0):=by
  classical
  have hex(i:ℕ)(j:ι):∃b d u v,
      (j∈I i → IncrementComponentTest (r i j) C b d) ∧
      (j∈I i → BddAbove (incrementErrorSet (M i) (c i) (Err i j) (r i j) C) →
        (incrementErrorSup (M i) (c i) (Err i j) (r i j) C)^2≤4*(incrementErrorValue (M i) (c i) (Err i j) b u v)^2):=by
    by_cases hj:j∈I i
    · by_cases h:BddAbove (incrementErrorSet (M i) (c i) (Err i j) (r i j) C)
      · obtain ⟨b,d,u,v,ht,he⟩:=(increment_error_sup_spec (hr i j hj) hC h).2.2
        exact ⟨b,d,u,v,fun _=>ht,fun _ _=>he⟩
      · exact ⟨0,0,0,0,fun _=>increment_component_test_zero (hr i j hj) hC,fun _ he=>False.elim (h he)⟩
    · exact ⟨0,0,0,0,fun he=>False.elim (hj he),fun he _=>False.elim (hj he)⟩
  choose b d u v hChoice using hex
  have hT:=hAny b d u v (fun i j hj=>(hChoice i j).1 hj)
  have hUpper:=hT.const_mul 4
  simp only [mul_zero] at hUpper
  refine squeeze_zero' (Eventually.of_forall (fun i=>div_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (hσ i).le)) ?_ hUpper
  filter_upwards [hB] with i hi
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hσ i).le
  rw [Finset.mul_sum]
  exact sum_le_sum (fun j hj=>(hChoice i j).2 hj (hi j hj))

end YauGap.Rotation
