module
public import YauGap.Rotation.ContactWeakPairing
public import YauGap.Rotation.ContactLocalExtension
public import YauGap.Rotation.ContactFixedBound

/-! Actual compact chart tests and a nonnegative constant-direction
metric decomposition. No assumed smoothness of the distance minimum. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Function YauGap Geometry Matrix
open scoped Topology ContDiff BigOperators InnerProductSpace NNReal Matrix
namespace YauGap.Rotation
variable {n:ℕ} {O:Set (E n)} {A:E n→Matrix (Fin n) (Fin n) ℝ}

def coordD (u:E n→ℝ) (x:E n) (i:Fin n) : ℝ := fderiv ℝ u x (coordinateVector i)

theorem compactTest_mul_smooth (hO:IsOpen O) {f ψ:E n→ℝ}
    (hψ:ContDiff ℝ ∞ ψ) (hs:tsupport ψ⊆O)
    (hf:∀ x∈O,ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ (fun x=>ψ x*f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x∈tsupport ψ
  · exact hψ.contDiffAt.mul (hf x (hs hx))
  · have h0 : ∀ᶠ y in 𝓝 x, y∉tsupport ψ :=
      (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
    have he : (fun x=>ψ x*f x)=ᶠ[𝓝 x](fun _=>0) := h0.mono fun y hy=>by
      change ψ y*f y=0
      rw [notMem_support.mp (fun h=>hy (subset_tsupport _ h)), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem normalMetric_entry_smooth {X:Matrix (Fin n) (Fin n) ℝ} {x:E n}
    (hA:∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x) (i j:Fin n) :
    ContDiffAt ℝ ∞ (fun y=>normalMetric X (A y) i j) x := by
  unfold normalMetric
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  intro l _
  apply ContDiffAt.mul _ contDiffAt_const
  apply ContDiffAt.sum
  intro k _
  exact contDiffAt_const.mul (hA k l)

theorem positiveWeight_smooth {x:E n} {δ:ℝ}
    (hA:∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x) (k:PositiveDirectionIndex n) :
    ContDiffAt ℝ ∞ (fun y=>positiveWeight δ (A y) k) x := by
  have hoff (i j:Fin n):ContDiffAt ℝ ∞ (fun y=>offDiagonal (A y) i j) x := by
    by_cases h:i=j
    · simpa [offDiagonal,h] using (contDiffAt_const:ContDiffAt ℝ ∞ (fun _:E n=> (0:ℝ)) x)
    · simpa [offDiagonal,h] using hA i j
  rcases k with i|⟨⟨i,j⟩,b⟩
  · exact (hA i i).sub contDiffAt_const
  · cases b
    · exact (contDiffAt_const.sub (hoff i j)).div contDiffAt_const (by norm_num)
    · exact (contDiffAt_const.add (hoff i j)).div contDiffAt_const (by norm_num)

def metricTest (X:Matrix (Fin n) (Fin n) ℝ) (δ:ℝ)
    (A:E n→Matrix (Fin n) (Fin n) ℝ) (ψ:E n→ℝ) (k:PositiveDirectionIndex n) (x:E n) : ℝ :=
  ψ x*positiveWeight δ (normalMetric X (A x)) k

theorem metricTest_smooth (hO:IsOpen O)
    (hA:∀ x∈O,∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x)
    {ψ:E n→ℝ} (hψ:ContDiff ℝ ∞ ψ) (hs:tsupport ψ⊆O)
    (X:Matrix (Fin n) (Fin n) ℝ) (δ:ℝ) (k:PositiveDirectionIndex n) :
    ContDiff ℝ ∞ (metricTest X δ A ψ k) := by
  apply compactTest_mul_smooth hO hψ hs
  intro x hx
  exact positiveWeight_smooth (normalMetric_entry_smooth (X:=X) (hA x hx)) k

theorem metricTest_compact {ψ:E n→ℝ} (hc:HasCompactSupport ψ)
    (X:Matrix (Fin n) (Fin n) ℝ) (δ:ℝ) (k:PositiveDirectionIndex n) :
    HasCompactSupport (metricTest X δ A ψ k) := hc.mul_right

theorem metricTest_nonneg {ψ:E n→ℝ} (hψ:∀ x,0≤ψ x)
    (X:Matrix (Fin n) (Fin n) ℝ) {δ:ℝ} (hδ:0≤δ)
    (hNear:∀ x∈tsupport ψ,(∀ i,(n:ℝ)*δ≤normalMetric X (A x) i i) ∧
      (∀ i j,i≠j→|normalMetric X (A x) i j|≤δ))
    (k:PositiveDirectionIndex n) (x:E n) :
    0≤metricTest X δ A ψ k x := by
  by_cases hx:x∈tsupport ψ
  · exact mul_nonneg (hψ x) (positiveWeight_nonneg hδ (hNear x hx).1 (hNear x hx).2 k)
  · have h0:ψ x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
    simp [metricTest,h0]

theorem metricTest_tensor {ψ:E n→ℝ} (X:Matrix (Fin n) (Fin n) ℝ)
    (hX:IsUnit X.det) (hSym:∀ x∈tsupport ψ,(A x)ᵀ=A x) (δ:ℝ) (x:E n) (i j:Fin n) :
    (∑ k,metricTest X δ A ψ k x*metricDirections X k i*metricDirections X k j)=ψ x*A x i j := by
  by_cases hx:x∈tsupport ψ
  · unfold metricTest
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    congr 1
    simpa only [mul_assoc] using metricDirection_tensor_eq X (A x) hX (hSym x hx) δ i j
  · have h0:ψ x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
    simp [metricTest,h0]

theorem metricTest_hessian {ψ F:E n→ℝ} (X:Matrix (Fin n) (Fin n) ℝ)
    (hX:IsUnit X.det) (hSym:∀ x∈tsupport ψ,(A x)ᵀ=A x)
    (δ:ℝ) (x:E n) :
    (∑ k,metricTest X δ A ψ k x*iteratedFDeriv ℝ 2 F x ![metricDirections X k,metricDirections X k]) =
      ψ x*(∑ i,∑ j,A x i j*localSecond F x (coordinateVector i) (coordinateVector j)) := by
  by_cases hx:x∈tsupport ψ
  · have hN:=normalMetric_symm (X:=X) (hSym x hx)
    have hS (i j:Fin n):normalMetric X (A x) i j=normalMetric X (A x) j i:=
      congrFun (congrFun hN j) i
    have H:=positiveDirection_trace (normalMetric X (A x)) hS δ
      (constantMetricDirections X coordinateVector) (fderiv ℝ (fderiv ℝ F) x)
    rw [metric_direction_transform,normalMetric_reconstruction hX] at H
    simp only [iteratedFDeriv_two_apply,metricTest,mul_assoc]
    rw [←Finset.mul_sum]
    congr 1
  · have h0:ψ x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
    simp [metricTest,h0]

theorem metricTest_pairing_pointwise (hO:IsOpen O)
    (hA:∀ x∈O,∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x)
    {ψ u:E n→ℝ} (hψ:ContDiff ℝ ∞ ψ) (hs:tsupport ψ⊆O)
    (X:Matrix (Fin n) (Fin n) ℝ)
    (hX:IsUnit X.det) (hSym:∀ x∈tsupport ψ,(A x)ᵀ=A x)
    (δ:ℝ) (x:E n) :
    (∑ k,fderiv ℝ (metricTest X δ A ψ k) x (metricDirections X k)*
       fderiv ℝ u x (metricDirections X k)) =
    (∑ j,coordD u x j*(∑ i,coordD ψ x i*A x i j)) +
      ∑ j,coordD u x j*(ψ x*∑ i,coordD (fun y=>A y i j) x i) := by
  let v:=metricDirections X
  let φ:=metricTest X δ A ψ
  let T (y:E n):Matrix (Fin n) (Fin n) ℝ:=ψ y • A y
  have hφ:∀ k,DifferentiableAt ℝ (φ k) x:=fun k=>
    ((metricTest_smooth hO hA hψ hs X δ k).differentiable (by simp)) x
  have he (i j:Fin n):(fun y=>∑ k,φ k y*v k i*v k j)=ᶠ[𝓝 x] fun y=>T y i j :=
    Eventually.of_forall fun y=>metricTest_tensor X hX hSym δ y i j
  have hpairs : (∑ k,fderiv ℝ (φ k) x (v k)*fderiv ℝ u x (v k))=
      ∑ j,coordD u x j*(∑ i,fderiv ℝ (fun y=>T y i j) x (coordinateVector i)) := by
    rw [directional_linear_pairing_expand]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact directional_tensor_derivative v φ T hφ he j
  change (∑ k,fderiv ℝ (φ k) x (v k)*fderiv ℝ u x (v k))=_
  rw [hpairs]
  have hprod (i j:Fin n):fderiv ℝ (fun y=>T y i j) x (coordinateVector i)=
      coordD ψ x i*A x i j+ψ x*coordD (fun y=>A y i j) x i := by
    by_cases hx:x∈tsupport ψ
    · change fderiv ℝ (ψ * (fun y=>A y i j)) x (coordinateVector i)=_
      rw [fderiv_mul (hψ.differentiable (by simp) x)
        ((hA x (hs hx) i j).differentiableAt (by simp))]
      simp [coordD,smul_eq_mul,mul_comm,add_comm]
    · have hz : ∀ᶠ y in 𝓝 x,y∉tsupport ψ :=
        (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
      have h0:ψ=ᶠ[𝓝 x](fun _=>0):=hz.mono
        fun y hy=>notMem_support.mp fun h=>hy (subset_tsupport _ h)
      have hT : (fun y=>T y i j)=ᶠ[𝓝 x](fun _=>0):=h0.mono fun y hy=>by
        change ψ y=0 at hy
        simp [T,hy]
      have hconst:fderiv ℝ (fun _:E n=>(0:ℝ)) x=0:=
        (hasFDerivAt_const (𝕜:=ℝ) (c:=(0:ℝ)) (x:=x)).fderiv
      have hD:fderiv ℝ ψ x=0:=h0.fderiv_eq.trans hconst
      rw [hT.fderiv_eq,hconst]
      simp [coordD,hD,h0.self_of_nhds]
  simp_rw [hprod]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum, mul_add,coordD]

end YauGap.Rotation
